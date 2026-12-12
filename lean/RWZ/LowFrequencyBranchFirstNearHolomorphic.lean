import RWZ.LowFrequencyBranchFirstNearKernel

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Finite true-kernel holomorphy wherever the entire finite comparison
segment has no reference zero. The following physical wrapper derives
this natural domain condition from its automatic near disk. -/
theorem actual_finite_kernel_differentiableOn (ell : ℕ) {A σ r t u : ℝ}
    (hA : 0 < A) (_hr : 0 < r) (htu : t ≤ u)
    (hne : ∀ s : ℂ, ‖s‖ ≤ r → ∀ a ∈ Icc t u,
      lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a) ≠ 0) :
    DifferentiableOn ℂ (fun s : ℂ => Frequency.finiteKernel ell s A σ t u) (Metric.ball 0 r) := by
  intro c hc
  have hcn : ‖c‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hc
  let δ := (r-‖c‖)/2
  have hδ : 0 < δ := by dsimp [δ];linarith
  let S : Set (ℂ × ℝ) := Metric.closedBall (0:ℂ) δ ×ˢ Icc t u
  let shift : ℂ × ℝ → ℂ × ℝ := fun p => (c+p.1,p.2)
  have hshift : Continuous shift := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hn (p : ℂ × ℝ) (hp : p ∈ S) :
      lowFrequencyAmplitudeSheetReference ell (c+p.1) (exteriorRayPoint A 0 σ p.2) ≠ 0 := by
    apply hne (c+p.1) ?_ p.2 hp.2
    have hp1 : ‖p.1‖ ≤ δ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1
    exact (norm_add_le _ _).trans (by dsimp [δ] at hp1;linarith)
  let F : ℂ → ℝ → ℂ := fun s a =>
    (lowFrequencyAmplitudeSheetReference ell (c+s) (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell (c+s) (exteriorRayPoint A 0 σ a))^2
  have hnum : Continuous (fun p : ℂ × ℝ =>
      lowFrequencyAmplitudeSheetReference ell (c+p.1) (exteriorRayPoint A 0 σ u)) :=
    (low_frequency_amplitude_sheet_frequency_continuous ell _).comp (continuous_const.add continuous_fst)
  have hden : Continuous (fun p : ℂ × ℝ =>
      lowFrequencyAmplitudeSheetReference ell (c+p.1) (exteriorRayPoint A 0 σ p.2)) :=
    (Frequency.actual_reference_joint_continuous ell (σ:=σ) hA).comp (f:=shift) hshift
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S :=
    (hnum.continuousOn.div hden.continuousOn hn).pow 2
  have hDbase := Frequency.actual_integrand_first_continuousOn ell (σ:=σ) hA u (shift '' S)
    (by rintro _ ⟨p,hp,rfl⟩;exact hn p hp)
  have hD : ContinuousOn (fun p : ℂ × ℝ => Frequency.integrandFirst ell A σ u (c+p.1,p.2)) S :=
    hDbase.comp (f:=shift) hshift.continuousOn (fun p hp => mem_image_of_mem shift hp)
  have hd : ∀ s ∈ Metric.closedBall (0:ℂ) δ, ∀ a ∈ Icc t u,
      HasDerivAt (fun w : ℂ => F w a) (Frequency.integrandFirst ell A σ u (c+s,a)) s := by
    intro s hs a ha
    exact (Frequency.actual_integrand_derivative ell A σ u a (c+s) (hn (s,a) ⟨hs,ha⟩)).comp_const_add c s
  have hf := (Frequency.compact_integral_first F
    (fun p : ℂ × ℝ => Frequency.integrandFirst ell A σ u (c+p.1,p.2)) hδ htu hF hD hd).differentiableAt
  have hg : DifferentiableAt ℂ (fun s : ℂ => Frequency.finiteKernel ell (c+s) A σ t u) 0 := hf
  have hkc : DifferentiableAt ℂ (fun s : ℂ => Frequency.finiteKernel ell s A σ t u) c := by
    simpa only [add_zero] using
      (differentiableAt_comp_const_add (f:=fun s : ℂ => Frequency.finiteKernel ell s A σ t u)
        (a:=(0:ℂ)) (b:=c)).mp hg
  exact hkc.differentiableWithinAt

theorem actual_sheet_residual_differentiableAt (ell : ℕ) {s Z : ℂ}
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ => lowFrequencyAmplitudeSheetPerturbation ell w Z) s := by
  have hlin : DifferentiableAt ℂ (fun w : ℂ => w*exteriorAnalyticRho Z) s :=
    differentiableAt_id.mul_const _
  have hP := (lowFrequencyAmplitudeComplexPolynomial ell).differentiableAt.comp s hlin
  have hQ := ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).differentiableAt.comp s hlin
  exact (hQ.div hP hp).const_mul _

/-- Actual interaction holomorphic on the automatic shrinking disk.
There is no caller holomorphy, nonzero-reference or desired jet premise. -/
theorem actual_near_holomorphic (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ r : ℝ, 0 < r ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ u : ℝ, 0 ≤ u → ∀ t ∈ Icc (0:ℝ) u,
        DifferentiableOn ℂ (fun s : ℂ => interaction ell s A σ t u) (Metric.ball 0 (r/(1+u))) := by
  obtain ⟨r,B,hr,_hB,hM⟩ := actual_near_reference_bound ell hA
  refine ⟨r,hr,?_⟩
  intro σ hσ u hu t ht
  have hn : ∀ s : ℂ, ‖s‖ ≤ r/(1+u) → ∀ a ∈ Icc t u,
      lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a) ≠ 0 := by
    intro s hs a ha
    exact (hM σ hσ u hu s hs a ⟨ht.1.trans ha.1,ha.2⟩).1
  have hK := actual_finite_kernel_differentiableOn ell hA (by positivity : 0 < r/(1+u)) ht.2 hn
  intro s hs
  have hsn : ‖s‖ ≤ r/(1+u) := (show ‖s‖ < r/(1+u) from by
    simpa only [Metric.mem_ball,dist_zero_right] using hs).le
  have hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)) ≠ 0 := by
    by_contra hz
    have hn0 := hn s hsn u ⟨ht.2,le_rfl⟩
    apply hn0
    simp only [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope,hz,zero_div,mul_zero]
  exact (hK s hs).mul ((actual_sheet_residual_differentiableAt ell hp).const_mul ((speed σ)^2)).differentiableWithinAt

end RWZ.LowFrequencyBranchFirst.Near
