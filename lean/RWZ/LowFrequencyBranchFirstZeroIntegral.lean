import RWZ.LowFrequencyBranchFirstZeroMain

namespace RWZ.LowFrequencyBranchFirst.ZeroTail
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_zero_remainder_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    Continuous (remainder ell A σ t) := by
  exact ((((low_frequency_amplitude_vertical_zero_kernel_regular ell (σ:=σ) hA).1 t).mul
    (low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA)).mul
      (low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ)).sub
        (continuous_const.mul (actual_main_continuous hA))

theorem actual_zero_remainder_tail (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U C : ℝ, 0 ≤ U ∧ t ≤ U ∧ 0 < C ∧ ∀ T : ℝ, U ≤ T →
      IntegrableOn (remainder ell A σ t) (Ioi T) ∧
      ‖∫ u : ℝ in Ioi T,remainder ell A σ t u‖ ≤ C*(1+Real.log (1+T)+1)/(1+T)^2 := by
  obtain ⟨U,C,hU,htU,hC,hbound⟩ := actual_zero_remainder_bound ell hell hA hσ t
  refine ⟨U,C,hU,htU,hC,?_⟩
  intro T hUT
  have hT : 0 ≤ T := hU.trans hUT
  have hw0 := Far.log_weight_cube_tail (by norm_num : (0:ℝ)≤1) hT
  let W := fun u : ℝ => C*((1+Real.log (1+u))/(1+u)^3)
  have hw : IntegrableOn W (Ioi T) := hw0.1.const_mul C
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T), ‖remainder ell A σ t u‖ ≤ W u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hT.trans hu.le
    calc
      _ ≤ C/(1+u)^3 := hbound u (hUT.trans hu.le)
      _ ≤ W u := by
        dsimp [W]
        rw [←mul_div_assoc]
        have hlog : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hi := hw.mono' (actual_zero_remainder_continuous ell hell hA hσ t).aestronglyMeasurable.restrict hle
  refine ⟨hi,(norm_integral_le_of_norm_le hw hle).trans ?_⟩
  change (∫ u : ℝ in Ioi T,C*((1+Real.log (1+u))/(1+u)^3)) ≤ _
  rw [MeasureTheory.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hw0.2 hC.le).trans_eq (by ring)

theorem actual_zero_tail_identity (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ t ≤ U ∧ ∀ T : ℝ, U ≤ T →
      IntegrableOn (fun u : ℝ => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (Ioi T) ∧
      (∫ u : ℝ in Ioi T,lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)=
        poleCoefficient ell/exteriorAnalyticRho (exteriorRayPoint A 0 σ T)+
          ∫ u : ℝ in Ioi T,remainder ell A σ t u := by
  obtain ⟨U,C,hU,htU,_hC,hr⟩ := actual_zero_remainder_tail ell hell hA hσ t
  refine ⟨U,hU,htU,?_⟩
  intro T hUT
  have hm := actual_main_integral hA hσ (hU.trans hUT)
  have hi := hm.1.const_mul (poleCoefficient ell)
  have he (u : ℝ) : lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u=
      poleCoefficient ell*mainDensity A σ u+remainder ell A σ t u := by
    unfold remainder mainDensity
    ring
  constructor
  · apply (hi.add (hr T hUT).1).congr
    exact Eventually.of_forall (fun u => (he u).symm)
  · simp_rw [he]
    rw [MeasureTheory.integral_add hi (hr T hUT).1,MeasureTheory.integral_const_mul,hm.2]
    ring

/-- Actual A0 outer tail has the SAME explicit double-pole coefficient
as the closed forcing, and a genuine o(nu) error on the matching scale.
The zero profile and two tangent normalizations are not assumed. -/
theorem actual_matched_zero_tail_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (_ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖(∫ u : ℝ in Ioi (R^2),
      lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
      poleCoefficient ell/exteriorAnalyticRho (exteriorRayPoint A 0 σ (R^2))‖) atTop (𝓝 0) := by
  obtain ⟨U,C,hU,_htU,hC,hr⟩ := actual_zero_remainder_tail ell hell hA hσ t
  obtain ⟨V,_hV,_htV,hzero⟩ := actual_zero_tail_identity ell hell hA hσ t
  have hlim := Far.matched_majorant_tendsto hC.le (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
  have hb : ∀ᶠ R : ℝ in atTop,
      0 ≤ R^3*‖(∫ u : ℝ in Ioi (R^2),lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
        poleCoefficient ell/exteriorAnalyticRho (exteriorRayPoint A 0 σ (R^2))‖ ∧
      R^3*‖(∫ u : ℝ in Ioi (R^2),lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
        poleCoefficient ell/exteriorAnalyticRho (exteriorRayPoint A 0 σ (R^2))‖ ≤ Far.matchedMajorant C 0 1 R := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop (max U V))] with R hR hUV
    constructor
    · positivity
    · have hRu : U ≤ R^2 := (le_max_left _ _).trans hUV
      have hRv : V ≤ R^2 := (le_max_right _ _).trans hUV
      rw [(hzero (R^2) hRv).2,add_sub_cancel_left]
      simpa only [Far.matchedMajorant,zero_mul,zero_div,add_zero] using
        mul_le_mul_of_nonneg_left (hr (R^2) hRu).2 (show 0 ≤ R^3 by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hlim

end RWZ.LowFrequencyBranchFirst.ZeroTail
