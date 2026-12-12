import RWZ.LowFrequencyBranchFirst
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Exact frequency derivative of the frozen reference, at any frequency.
This is not an assumed derivative of the physical UP family. -/
noncomputable def referenceFirst (ell : ℕ) (s Z : ℂ) : ℂ :=
  Complex.exp (-s*Z)*
    (exteriorAnalyticRho Z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (s*exteriorAnalyticRho Z)-
      Z*(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z))/
        (exteriorAnalyticRho Z)^ell

theorem reference_frequency_derivative (ell : ℕ) (s Z : ℂ) :
    HasDerivAt (fun w => lowFrequencyAmplitudeSheetReference ell w Z) (referenceFirst ell s Z) s := by
  have hp := ((lowFrequencyAmplitudeComplexPolynomial ell).hasDerivAt (s*exteriorAnalyticRho Z)).comp s
    ((hasDerivAt_id s).mul_const (exteriorAnalyticRho Z))
  have he := (((hasDerivAt_id s).neg).mul_const Z).cexp
  convert (he.mul hp).div_const ((exteriorAnalyticRho Z)^ell) using 1
  · funext w
    dsimp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope]
    ring
  · dsimp [referenceFirst]
    ring

theorem actual_ray_rho_continuous {A σ : ℝ} (hA : 0 < A) :
    Continuous (fun u : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (low_frequency_amplitude_vertical_comp_derivative A σ u
    (low_frequency_amplitude_sheet_rho_derivative _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ u).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA)))).continuousAt

theorem actual_reference_joint_continuous (ell : ℕ) {A σ : ℝ} (hA : 0 < A) :
    Continuous (fun p : ℂ × ℝ =>
      lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2)) := by
  have hr : Continuous (fun p : ℂ × ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ p.2)) :=
    (actual_ray_rho_continuous (σ:=σ) hA).comp continuous_snd
  have hZ : Continuous (fun p : ℂ × ℝ => exteriorRayPoint A 0 σ p.2) := by
    unfold exteriorRayPoint
    fun_prop
  have hn (p : ℂ × ℝ) : exteriorAnalyticRho (exteriorRayPoint A 0 σ p.2) ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ p.2).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  unfold lowFrequencyAmplitudeSheetReference lowFrequencyAmplitudeEnvelope
  exact ((continuous_fst.neg.mul hZ).cexp).mul
    (((lowFrequencyAmplitudeComplexPolynomial ell).continuous.comp (continuous_fst.mul hr)).div
      (hr.pow ell) (fun p => pow_ne_zero _ (hn p)))

theorem actual_reference_first_joint_continuous (ell : ℕ) {A σ : ℝ} (hA : 0 < A) :
    Continuous (fun p : ℂ × ℝ => referenceFirst ell p.1 (exteriorRayPoint A 0 σ p.2)) := by
  have hr : Continuous (fun p : ℂ × ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ p.2)) :=
    (actual_ray_rho_continuous (σ:=σ) hA).comp continuous_snd
  have hZ : Continuous (fun p : ℂ × ℝ => exteriorRayPoint A 0 σ p.2) := by
    unfold exteriorRayPoint
    fun_prop
  have hn (p : ℂ × ℝ) : exteriorAnalyticRho (exteriorRayPoint A 0 σ p.2) ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ p.2).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have hp := (lowFrequencyAmplitudeComplexPolynomial ell).continuous.comp (continuous_fst.mul hr)
  have hp' := (lowFrequencyAmplitudeComplexPolynomial ell).derivative.continuous.comp (continuous_fst.mul hr)
  exact (((continuous_fst.neg.mul hZ).cexp).mul ((hr.mul hp').sub (hZ.mul hp))).div
    (hr.pow ell) (fun p => pow_ne_zero _ (hn p))

/-- A genuine automatic complex frequency neighborhood on each finite
ray interval. Nonvanishing is derived by compactness from the actual
reference at zero, rather than supplied by the caller. -/
theorem actual_finite_reference_nonzero (ell : ℕ) {A σ : ℝ} (hA : 0 < A) (t u : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, ‖s‖ ≤ δ → ∀ a ∈ Icc t u,
      lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a) ≠ 0 := by
  let N : Set (ℂ × ℝ) := {p | lowFrequencyAmplitudeSheetReference ell p.1
    (exteriorRayPoint A 0 σ p.2) ≠ 0}
  have hN : IsOpen N := isOpen_ne.preimage (actual_reference_joint_continuous ell hA)
  have hsub : ({(0:ℂ)} : Set ℂ) ×ˢ Icc t u ⊆ N := by
    intro p hp
    have hp0 : p.1=0 := hp.1
    change lowFrequencyAmplitudeSheetReference ell p.1 (exteriorRayPoint A 0 σ p.2) ≠ 0
    rw [hp0,zero_reference]
    apply div_ne_zero
    · unfold lowFrequencyActualUPConstant
      exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
    · apply pow_ne_zero
      exact exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
        change 0 < (exteriorRayPoint A 0 σ p.2).re
        simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  obtain ⟨S,T,hS,_hT,h0,hI,hST⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hN hsub
  have h0S : (0:ℂ) ∈ S := h0 (by simp only [mem_singleton_iff])
  obtain ⟨ε,hε,hεS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds h0S)
  refine ⟨ε/2,by positivity,?_⟩
  intro s hs a ha
  change (s,a) ∈ N
  apply hST
  refine ⟨hεS ?_,hI ha⟩
  rw [Metric.mem_ball,dist_zero_right]
  linarith

end RWZ.LowFrequencyBranchFirst.Frequency
