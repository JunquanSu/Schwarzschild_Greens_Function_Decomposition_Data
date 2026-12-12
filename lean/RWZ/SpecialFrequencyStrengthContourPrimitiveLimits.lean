import RWZ.SpecialFrequencyStrengthContourPhysicalPrimitive
import RWZ.SpecialFrequencyStrengthContourDownVariation

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology Interval
set_option maxHeartbeats 2000000

noncomputable def strengthContourBankPrimitiveLimit (σ:ℝ) : ℂ :=
  strengthContourPhysicalPrimitive (base 1 bankDerivativeHeight σ)+strengthContourFarJetW σ 0/8

/-- Actual radial-primitive limit on each decaying physical ray. Its
constant is derived from the ACTUAL frequency variation and convergent
improper integral, never supplied as a continuation/Stokes premise. -/
theorem strength_contour_actual_primitive_limit {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    Tendsto (fun t:ℝ => strengthContourRadialPrimitive (strengthContourRho σ t)) atTop
      (𝓝 (strengthContourBankPrimitiveLimit σ)) := by
  let f := fun t:ℝ => (strengthContourFar σ t (-4))^2
  have hi : IntegrableOn f (Ioi 0) := by
    simpa only [f,pow_two] using strength_contour_product_integrable hσ (by simp : (-4:ℂ)∈closedBall (-4:ℂ) (1/8:ℝ))
  have hc : Continuous f := (strength_contour_far_value_continuous hσ (by simp)).pow 2
  have hbase : strengthContourPoint σ 0=base 1 bankDerivativeHeight σ := by simp [strengthContourPoint,point,base]
  have he (T:ℝ) (hT:0≤T) : strengthContourPhysicalPrimitive (strengthContourPoint σ T)=
      strengthContourPhysicalPrimitive (base 1 bankDerivativeHeight σ)+
        speed bankDerivativeTilt σ*(∫u in (0:ℝ)..T,f u) := by
    have hcc : Continuous (fun u => speed bankDerivativeTilt σ*f u) := continuous_const.mul hc
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => strength_contour_physical_far_derivative hσ
        (by rw [uIcc_of_le hT] at hu; exact hu.1)) (hcc.intervalIntegrable (μ:=volume) 0 T)
    rw [intervalIntegral.integral_const_mul,hbase] at hh
    linear_combination -hh
  have hI := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hr := (tendsto_const_nhds (x:=strengthContourPhysicalPrimitive (base 1 bankDerivativeHeight σ))).add
    (hI.const_mul (speed bankDerivativeTilt σ))
  change Tendsto (fun t:ℝ => strengthContourPhysicalPrimitive (strengthContourPoint σ t)) atTop _
  have hJ := strength_contour_actual_far_jet_integral hσ
  change strengthContourFarJetW σ 0=8*speed bankDerivativeTilt σ*(∫u in Ioi (0:ℝ),f u) at hJ
  unfold strengthContourBankPrimitiveLimit
  rw [hJ]
  convert hr.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun T hT => (he T hT).symm)) using 1
  ring

theorem strength_contour_actual_down_primitive {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    strengthContourPhysicalPrimitive (base 1 bankDerivativeHeight σ)-strengthContourPhysicalPrimitive 1 =
      ExteriorJost.speed σ*(∫t in Icc (0:ℝ) bankDerivativeHeight,(strengthContourDown σ t (-4)).1^2) := by
  have hc : Continuous (fun t => (strengthContourDown σ t (-4)).1^2) :=
    (continuous_fst.comp (strength_contour_down_continuous hσ (by norm_num : (-4:ℂ)≠0))).pow 2
  have hcc : Continuous (fun t => -ExteriorJost.speed σ*(strengthContourDown σ t (-4)).1^2) :=
    continuous_const.mul hc
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => strength_contour_physical_down_derivative hσ
      (by rw [uIcc_of_le bank_derivative_height_positive.le] at ht; exact ht.1))
    (hcc.intervalIntegrable (μ:=volume) 0 bankDerivativeHeight)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le bank_derivative_height_positive.le,
    ←integral_Icc_eq_integral_Ioc,descent_endpoint] at hh
  have hbase : descentPoint 1 bankDerivativeHeight σ 0=base 1 bankDerivativeHeight σ := by simp [descentPoint]
  rw [hbase] at hh
  linear_combination hh

theorem strength_contour_actual_bank_primitive (σ:ℝ) (hσ:σ=1 ∨ σ=-1) :
    strengthContourBankPrimitiveLimit σ=strengthContourPhysicalPrimitive 1+
      strengthContourDownJetW σ bankDerivativeHeight/8 := by
  have hp := strength_contour_actual_down_primitive hσ
  have hd := strength_contour_actual_down_jet_integral hσ
  dsimp [strengthContourBankPrimitiveLimit]
  linear_combination hp-hd/8

theorem strength_contour_actual_q_primitive :
    strengthContourBankPrimitiveLimit 1-strengthContourBankPrimitiveLimit (-1)=
      Complex.I*(strengthDerivativeActual:ℂ) := by
  rw [strength_contour_actual_bank_primitive 1 (Or.inl rfl),
    strength_contour_actual_bank_primitive (-1) (Or.inr rfl)]
  have hh := strength_contour_down_actual_bank_difference
  linear_combination hh/8

end RWZ
