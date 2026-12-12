import RWZ.LowFrequencyBranchFirstKernelTail

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def actualFullFirstRemainder (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  actualKernelFirst ell A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ u+actualWeightedRemainder ell A σ t u

/-- Product rule for the SAME finite true-kernel interaction. The zero
Jost ratio is the derived actual limit, not an arbitrary input profile. -/
theorem actual_interaction_first_decomposition (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    deriv (fun s : ℂ => finiteKernel ell s A σ t u*
      ((speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u))) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u =
        speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          exteriorAnalyticRho (exteriorRayPoint A 0 σ u)+actualFullFirstRemainder ell A σ t u := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hK := actual_finite_kernel_derivative ell (σ:=σ) hA t u htu
  have hR := (low_frequency_amplitude_actual_sheet_residual_first_jet ell (by omega) _ hZ).const_mul ((speed σ)^2)
  have hd := (hK.mul hR).deriv
  have hk0 : finiteKernel ell 0 A σ t u=lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u := by
    simpa only [Complex.ofReal_zero,neg_zero] using actual_finite_kernel_dictionary ell 0 A σ t u htu
  have hr0 : (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)=
      lowFrequencyAmplitudeVerticalR ell 0 A σ u := by
    simp only [lowFrequencyAmplitudeVerticalR,Complex.ofReal_zero,neg_zero]
  rw [hd,hk0,hr0]
  rw [←hK.deriv,←actual_kernel_first_eq_deriv ell hell hA hσ t u htu,←hR.deriv]
  have hzero := actual_zero_kernel_residual_derivative ell hell hA hσ t u htu
  unfold actualFullFirstRemainder actualWeightedRemainder actualRemainderDensity
  rw [add_mul,hzero]
  ring

theorem actual_full_first_remainder_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    Continuous (actualFullFirstRemainder ell A σ t) := by
  exact ((((actual_kernel_first_continuous ell hA t).mul
    (low_frequency_amplitude_vertical_zero_R_continuous ell hA)).mul
      (low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ)).add
        (actual_weighted_remainder_continuous ell hell hA hσ t))

theorem actual_full_first_remainder_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ U : ℝ, 0 ≤ U ∧ t ≤ U ∧ IntegrableOn (actualFullFirstRemainder ell A σ t) (Ioi U) := by
  obtain ⟨U,hU,htU,hi⟩ := actual_weighted_remainder_integrable ell hell hA hσ t
  have hk := (actual_kernel_jet_density_integrable ell hell hA hσ ht).mono_set (Ioi_subset_Ioi htU)
  exact ⟨U,hU,htU,hk.add hi⟩

/-- Full literal zero-frequency first-variation forcing on every finite
cutoff, with its unit logarithm and genuine L1 remainder. This theorem
does NOT assert convergence of nonzero-frequency difference quotients. -/
theorem actual_full_finite_first_forcing (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t B : ℝ) (htB : t ≤ B) :
    (∫ u in t..B,deriv (fun s : ℂ => finiteKernel ell s A σ t u*
      ((speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u))) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) =
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ B))-
          Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))+
            ∫ u in t..B,actualFullFirstRemainder ell A σ t u := by
  have he : (∫ u in t..B,deriv (fun s : ℂ => finiteKernel ell s A σ t u*
      ((speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u))) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) =
      ∫ u in t..B,speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ u)+actualFullFirstRemainder ell A σ t u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    exact actual_interaction_first_decomposition ell hell hA hσ t u hu.1
  rw [he,intervalIntegral.integral_add
    ((actual_log_density_continuous hA).intervalIntegrable t B)
    ((actual_full_first_remainder_continuous ell hell hA hσ t).intervalIntegrable t B)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => actual_log_rho_ray_derivative hA u)
    ((actual_log_density_continuous hA).intervalIntegrable t B)]

end RWZ.LowFrequencyBranchFirst.Frequency
