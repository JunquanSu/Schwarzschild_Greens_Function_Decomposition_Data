import RWZ.LowFrequencyBranchFirstEnvelope
import RWZ.LowFrequencyAmplitudeOriginZero

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def actualWeightedRemainder (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  actualRemainderDensity ell A σ t u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u+
    (speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
      exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*(lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1)

theorem actual_log_density_bound {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      ‖speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ u)‖ ≤ C/(1+u) := by
  obtain ⟨c,C0,hc,_hC0,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  refine ⟨(1+1/c)/c,by positivity,?_⟩
  intro u hu
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have him : |(exteriorRayPoint A 0 σ u).im|=u := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
  have hl : c*(1+u) ≤ ‖r‖ := by
    simpa only [him] using (hgeom (exteriorRayPoint A 0 σ u) (by simp [exterior_ray_re])).1
  have hcn : c ≤ ‖r‖ := by nlinarith
  have hr : 0 < ‖r‖ := hc.trans_le hcn
  have hF : ‖lowFrequencyAmplitudeF r‖ ≤ 1+1/c := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖1/r‖ := norm_sub_le _ _
      _ = 1+1/‖r‖ := by simp [norm_div]
      _ ≤ _ := add_le_add_left (one_div_le_one_div_of_le hc hcn) _
  have hv : ‖speed σ‖=1 := by rcases hσ with rfl|rfl <;> simp [speed]
  change ‖speed σ*lowFrequencyAmplitudeF r/r‖ ≤ _
  rw [norm_div,norm_mul,hv,one_mul]
  calc
    _ ≤ (1+1/c)/‖r‖ := div_le_div_of_nonneg_right hF hr.le
    _ ≤ (1+1/c)/(c*(1+u)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ = _ := by rw [div_div]

/-- The actual zero-profile weighted residual-jet forcing has the SAME
unit logarithm, with an automatic inverse-square remainder bound. -/
theorem actual_weighted_remainder_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U C : ℝ, 0 ≤ U ∧ t ≤ U ∧ 0 < C ∧ ∀ u : ℝ, U ≤ u →
      ‖actualWeightedRemainder ell A σ t u‖ ≤ C/(1+u)^2 := by
  obtain ⟨U,CR,hU,ht,hCR,hR⟩ := actual_remainder_tail_bound ell hell hA hσ t
  obtain ⟨CE,hCE,hE⟩ := actual_zero_ratio_tail_gain ell hell hA hσ
  obtain ⟨CL,hCL,hL⟩ := actual_log_density_bound hA hσ
  refine ⟨U,CR*(1+CE)+CL*CE,hU,ht,by positivity,?_⟩
  intro u hu
  have hu0 : 0 ≤ u := hU.trans hu
  have hEp : ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ u‖ ≤ 1+CE := by
    have hb := hE u hu0
    have he : lowFrequencyAmplitudeVerticalZeroRatio ell A σ u =
        (lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1)+1 := by ring
    calc
      _ ≤ ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1‖+1 := by
        conv_lhs => rw [he]
        simpa only [norm_one] using norm_add_le (lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1) (1:ℂ)
      _ ≤ 1+CE := by
        have hh : CE/(1+u) ≤ CE := (div_le_self hCE.le (by linarith))
        linarith
  unfold actualWeightedRemainder
  calc
    _ ≤ ‖actualRemainderDensity ell A σ t u‖*‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ u‖+
        ‖speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          exteriorAnalyticRho (exteriorRayPoint A 0 σ u)‖*‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1‖ := by
      simpa only [norm_mul] using norm_add_le
        (actualRemainderDensity ell A σ t u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)
        ((speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*(lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1))
    _ ≤ (CR/(1+u)^2)*(1+CE)+(CL/(1+u))*(CE/(1+u)) := add_le_add
      (mul_le_mul (hR u hu) hEp (norm_nonneg _) (by positivity))
      (mul_le_mul (hL u hu0) (hE u hu0) (norm_nonneg _) (by positivity))
    _ = _ := by field_simp [show 1+u ≠ 0 by linarith]; ring

theorem actual_weighted_remainder_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    Continuous (actualWeightedRemainder ell A σ t) := by
  have hE := low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ
  exact ((actual_remainder_continuous ell hA t).mul hE).add
    ((actual_log_density_continuous hA).mul (hE.sub continuous_const))

theorem actual_weighted_remainder_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ t ≤ U ∧ IntegrableOn (actualWeightedRemainder ell A σ t) (Ioi U) := by
  obtain ⟨U,C,hU,ht,hC,hb⟩ := actual_weighted_remainder_bound ell hell hA hσ t
  have hw : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi U) := by
    simpa only [mul_one_div] using (inverse_square_tail hU).1.const_mul C
  refine ⟨U,hU,ht,hw.mono' (actual_weighted_remainder_continuous ell hell hA hσ t).aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hb u hu.le

/-- Concrete first-variation forcing on the actual-derived ZERO Jost
profile. The profile is the frozen limit of actual nonzero frequencies.
This is still the residual-jet term, not the complete UP first jet. -/
theorem actual_weighted_finite_counterterm (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t B : ℝ) (htB : t ≤ B) :
    (∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      deriv (fun s : ℂ => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s
        (exteriorRayPoint A 0 σ u)) 0*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) =
      Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ B))-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))+
          ∫ u in t..B, actualWeightedRemainder ell A σ t u := by
  have he : (∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      deriv (fun s : ℂ => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s
        (exteriorRayPoint A 0 σ u)) 0*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) =
      ∫ u in t..B, speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ u)+actualWeightedRemainder ell A σ t u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only
    rw [actual_zero_kernel_residual_derivative ell hell hA hσ t u hu.1]
    unfold actualWeightedRemainder actualRemainderDensity
    ring
  rw [he,intervalIntegral.integral_add
    ((actual_log_density_continuous hA).intervalIntegrable t B)
    ((actual_weighted_remainder_continuous ell hell hA hσ t).intervalIntegrable t B)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => actual_log_rho_ray_derivative hA u)
    ((actual_log_density_continuous hA).intervalIntegrable t B)]

end RWZ.LowFrequencyBranchFirst
