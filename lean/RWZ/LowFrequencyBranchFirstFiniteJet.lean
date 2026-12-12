import RWZ.LowFrequencyBranchFirstCompactIntegral

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def finiteKernel (ell : ℕ) (s : ℂ) (A σ t u : ℝ) : ℂ :=
  ∫ a in t..u, (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
    lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a))^2

theorem actual_finite_kernel_dictionary (ell : ℕ) (ν A σ t u : ℝ) (htu : t ≤ u) :
    finiteKernel ell (-(ν:ℂ)) A σ t u = lowFrequencyAmplitudeVerticalKernel ell ν A σ t u := by
  simp only [finiteKernel,lowFrequencyAmplitudeVerticalKernel,max_eq_right htu]

noncomputable def integrandFirst (ell : ℕ) (A σ u : ℝ) (p : ℂ × ℝ) : ℂ :=
  2*((referenceFirst ell p.1 (exteriorRayPoint A 0 σ u)*
      lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2)-
    lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ u)*
      referenceFirst ell p.1 (exteriorRayPoint A 0 σ p.2))/
    (lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2))^2)*
    (lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2))

theorem actual_integrand_derivative (ell : ℕ) (A σ u a : ℝ) (s : ℂ)
    (hn : lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a) ≠ 0) :
    HasDerivAt (fun w : ℂ => (lowFrequencyAmplitudeSheetReference ell w (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell w (exteriorRayPoint A 0 σ a))^2)
      (integrandFirst ell A σ u (s,a)) s := by
  apply (((reference_frequency_derivative ell s _).div
    (reference_frequency_derivative ell s _) hn).pow 2).congr_deriv
  dsimp [integrandFirst]
  ring

theorem actual_integrand_first_continuousOn (ell : ℕ) {A σ : ℝ} (hA : 0 < A) (u : ℝ)
    (S : Set (ℂ × ℝ))
    (hS : ∀ p ∈ S, lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2) ≠ 0) :
    ContinuousOn (integrandFirst ell A σ u) S := by
  have hd := actual_reference_joint_continuous ell (σ:=σ) hA
  have hd' := actual_reference_first_joint_continuous ell (σ:=σ) hA
  have hg : Continuous (fun p : ℂ × ℝ => (p.1,u)) := continuous_fst.prodMk continuous_const
  have hn : Continuous (fun p : ℂ × ℝ => lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ u)) :=
    (low_frequency_amplitude_sheet_frequency_continuous ell _).comp continuous_fst
  have hn' : Continuous (fun p : ℂ × ℝ => referenceFirst ell p.1 (exteriorRayPoint A 0 σ u)) :=
    hd'.comp (f := fun p : ℂ × ℝ => (p.1,u)) hg
  exact (continuousOn_const.mul (((hn'.continuousOn.mul hd.continuousOn).sub
    (hn.continuousOn.mul hd'.continuousOn)).div (hd.pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (hS p hp)))).mul
    (hn.continuousOn.div hd.continuousOn hS)

/-- Frequency differentiation is justified on each FINITE true-kernel
interval by a derived common complex neighborhood, compact derivative
bound and finite-measure domination. No unrenormalized infinite integral
is differentiated. -/
theorem actual_finite_kernel_derivative (ell : ℕ) {A σ : ℝ} (hA : 0 < A)
    (t u : ℝ) (htu : t ≤ u) :
    HasDerivAt (fun s : ℂ => finiteKernel ell s A σ t u)
      (∫ a in t..u, integrandFirst ell A σ u (0,a)) 0 := by
  obtain ⟨δ,hδ,hne⟩ := actual_finite_reference_nonzero ell hA t u
  let S : Set (ℂ × ℝ) := Metric.closedBall (0:ℂ) δ ×ˢ Icc t u
  have hn (p : ℂ × ℝ) (hp : p ∈ S) :
      lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2) ≠ 0 := by
    apply hne p.1
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1
    · exact hp.2
  have hcont := actual_integrand_first_continuousOn ell hA u S hn
  let F : ℂ → ℝ → ℂ := fun s a =>
    (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a))^2
  have hden := actual_reference_joint_continuous ell (σ:=σ) hA
  have hnum : Continuous (fun p : ℂ × ℝ =>
      lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ u)) :=
    (low_frequency_amplitude_sheet_frequency_continuous ell _).comp continuous_fst
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S :=
    (hnum.continuousOn.div hden.continuousOn hn).pow 2
  have hd : ∀ s ∈ Metric.closedBall (0:ℂ) δ, ∀ a ∈ Icc t u,
      HasDerivAt (fun w => F w a) (integrandFirst ell A σ u (s,a)) s := by
    intro s hs a ha
    exact actual_integrand_derivative ell A σ u a s (hn (s,a) ⟨hs,ha⟩)
  exact compact_integral_first F (integrandFirst ell A σ u) hδ htu hF hcont hd

theorem actual_integrand_zero_formula (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (u a : ℝ) :
    integrandFirst ell A σ u (0,a) =
      2*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1))*
      (lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ u)/
        lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ a))^2 := by
  have hZ (b : ℝ) : exteriorRayPoint A 0 σ b ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ b).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hn : lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ a) ≠ 0 := by
    simpa only [lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero] using
      (low_frequency_amplitude_vertical_M_zero_nonzero ell (σ:=σ) hA a)
  exact (actual_integrand_derivative ell A σ u a 0 hn).unique
    (actual_kernel_integrand_first ell (by omega) (hZ u) (hZ a))

/-- Literal derived zero-frequency jet of the true FINITE kernel, with
the inverse-log sheet and both endpoint values retained. -/
theorem actual_finite_kernel_zero_jet (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (t u : ℝ) (htu : t ≤ u) :
    HasDerivAt (fun s : ℂ => finiteKernel ell s A σ t u)
      (∫ a in t..u, 2*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1))*
        (lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ a))^2) 0 := by
  apply (actual_finite_kernel_derivative ell hA t u htu).congr_deriv
  apply intervalIntegral.integral_congr
  intro a _
  exact actual_integrand_zero_formula ell hell hA u a

/-- The very kernel already used by the physical NIA Volterra theorem,
with nu as its real frequency parameter. The minus from s=-nu is kept. -/
theorem actual_nia_finite_kernel_derivative (ell : ℕ) {A σ : ℝ} (hA : 0 < A)
    (t u : ℝ) (htu : t ≤ u) :
    HasDerivAt (fun ν : ℝ => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u)
      (-(∫ a in t..u,integrandFirst ell A σ u (0,a))) 0 := by
  have hf := actual_finite_kernel_derivative ell (σ:=σ) hA t u htu
  have hn : HasDerivAt (fun s : ℂ => -s) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).neg
  have hh := (show HasDerivAt _ _ (-(0:ℂ)) from by simpa only [neg_zero] using hf).comp (0:ℂ) hn
  convert hh.comp_ofReal using 1
  · funext ν
    exact (actual_finite_kernel_dictionary ell ν A σ t u htu).symm
  · ring

end RWZ.LowFrequencyBranchFirst.Frequency
