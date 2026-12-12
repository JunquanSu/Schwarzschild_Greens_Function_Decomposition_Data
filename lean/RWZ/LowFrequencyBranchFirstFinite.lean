import RWZ.LowFrequencyBranchFirstTail

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_rho_slit {Z : ℂ} (hZ : Z ∈ exteriorAnalyticDomain) :
    exteriorAnalyticRho Z ∈ Complex.slitPlane := by
  have h := (exterior_analytic_inverse Z hZ).1
  rw [Complex.mem_slitPlane_iff] at h ⊢
  rcases h with hr|hi
  · left
    simp only [Complex.sub_re,Complex.one_re] at hr
    linarith
  · right
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using hi

theorem actual_log_rho_ray_derivative {A σ : ℝ} (hA : 0 < A) (u : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ v)))
      (speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ u)) u := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hh := (Complex.hasDerivAt_log (actual_rho_slit hZ)).comp _
    (low_frequency_amplitude_sheet_rho_derivative _ hZ)
  apply (low_frequency_amplitude_vertical_comp_derivative A σ u hh).congr_deriv
  ring

theorem actual_log_density_continuous {A σ : ℝ} (hA : 0 < A) :
    Continuous (fun u : ℝ => speed σ*
      lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ u)) := by
  let r := fun u : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hZ (u : ℝ) : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (u : ℝ) : r u ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ u)).1
  have hc : Continuous r := continuous_iff_continuousAt.mpr (fun u =>
    (low_frequency_amplitude_vertical_comp_derivative A σ u
      (low_frequency_amplitude_sheet_rho_derivative _ (hZ u))).continuousAt)
  exact (continuous_const.mul (continuous_const.sub (continuous_const.div hc hr))).div hc hr

/-- The finite ACTUAL residual-jet forcing is its explicit logarithm
plus a genuine integrable tail density. No infinite unrenormalized
derivative or desired physical UP first remainder is used as a premise. -/
theorem actual_finite_counterterm (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t B : ℝ) (htB : t ≤ B) :
    (∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      deriv (fun s : ℂ => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s
        (exteriorRayPoint A 0 σ u)) 0) =
      Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ B))-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))+
          ∫ u in t..B, actualRemainderDensity ell A σ t u := by
  have he : (∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      deriv (fun s : ℂ => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s
        (exteriorRayPoint A 0 σ u)) 0) =
      ∫ u in t..B, speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ u)+actualRemainderDensity ell A σ t u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only
    rw [actual_zero_kernel_residual_derivative ell hell hA hσ t u hu.1]
    unfold actualRemainderDensity
    ring
  rw [he,intervalIntegral.integral_add
    ((actual_log_density_continuous hA).intervalIntegrable t B)
    ((actual_remainder_continuous ell hA t).intervalIntegrable t B)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => actual_log_rho_ray_derivative hA u)
    ((actual_log_density_continuous hA).intervalIntegrable t B)]

end RWZ.LowFrequencyBranchFirst
