import RWZ.QNMFirstCorrectionRays

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def unitBound : ℝ := 1+3*‖besselSecondUnitConstant⁻¹‖

theorem unit_bound_positive : 0<unitBound := by unfold unitBound;positivity

theorem recessive_unit_bound {z : ℂ} (hz : z∈Complex.slitPlane) (hn : 1≤‖z‖) :
    ‖besselK1UnitRecessiveState z‖≤unitBound*Real.exp (-z.re) := by
  have he := bessel_bounds_complex_scaled_value_error hz
  have hc : besselSecondUnitConstant⁻¹*(Complex.exp z*besselK1CanonicalState z-besselSecondUnitConstant)=
      Complex.exp z*besselK1UnitRecessiveState z-1 := by
    unfold besselK1UnitRecessiveState
    field_simp [bessel_second_unit_constant_ne_zero]
  have hh := mul_le_mul_of_nonneg_left he (norm_nonneg besselSecondUnitConstant⁻¹)
  rw [←norm_mul,hc] at hh
  have hC : ‖Complex.exp z*besselK1UnitRecessiveState z‖≤unitBound := by
    calc
      _≤‖Complex.exp z*besselK1UnitRecessiveState z-1‖+1 := by
        simpa using norm_add_le (Complex.exp z*besselK1UnitRecessiveState z-1) (1:ℂ)
      _≤‖besselSecondUnitConstant⁻¹‖*(3/‖z‖)+1 := add_le_add_right hh _
      _≤unitBound := by
        have hd : 3/‖z‖≤3 := (div_le_iff₀ (zero_lt_one.trans_le hn)).mpr (by linarith)
        have hm := mul_le_mul_of_nonneg_left hd (norm_nonneg besselSecondUnitConstant⁻¹)
        dsimp [unitBound]
        linarith
  rw [norm_mul,Complex.norm_exp] at hC
  have hmul := mul_le_mul_of_nonneg_left hC (Real.exp_pos (-z.re)).le
  have hcan : Real.exp (-z.re)*Real.exp z.re=1 := by rw [←Real.exp_add];simp
  calc
    _=Real.exp (-z.re)*(Real.exp z.re*‖besselK1UnitRecessiveState z‖) := by rw [←mul_assoc,hcan,one_mul]
    _≤Real.exp (-z.re)*unitBound := hmul
    _=_ := mul_comm _ _

theorem regular_unit_bound {z : ℂ} (hz : z.im≠0) (hn : 1≤‖z‖) :
    ‖besselSecondScaledRegularState z‖≤unitBound*(Real.exp z.re+Real.exp (-z.re)) := by
  have hs : z∈Complex.slitPlane := Or.inr hz
  have hns : -z∈Complex.slitPlane := Or.inr (by simpa using hz)
  have hv := recessive_unit_bound hs hn
  have hw := recessive_unit_bound hns (by simpa using hn)
  simp only [Complex.neg_re,neg_neg] at hw
  rcases lt_or_gt_of_ne hz with hm|hp
  · rw [bessel_unit_connection_lower hm]
    exact (norm_add_le _ _).trans (by simpa only [norm_mul,norm_I,one_mul,mul_add] using add_le_add hw hv)
  · rw [bessel_unit_connection_upper hp]
    exact (norm_sub_le _ _).trans (by simpa only [norm_mul,norm_I,one_mul,mul_add] using add_le_add hw hv)

theorem sqrt_norm_cube {z : ℂ} (hz : z∈Complex.slitPlane) :
    ‖besselSecondSqrt z‖^3=‖z‖*sqrt ‖z‖ := by
  have hsq := congrArg norm (bessel_second_sqrt_sq hz)
  simp only [norm_pow] at hsq
  have hr : sqrt ‖z‖=‖besselSecondSqrt z‖ := by rw [←hsq,Real.sqrt_sq (norm_nonneg _)]
  rw [hr,pow_succ,hsq]

theorem regular_square_strip_bound {z : ℂ} (hz : z.im≠0)
    (hx : 0≤z.re) (hx1 : z.re≤1) (hn : 1≤‖z‖) :
    ‖regularSquareKernel z‖≤(2*unitBound*Real.exp 1)^2/(‖z‖*sqrt ‖z‖) := by
  have hu := regular_unit_bound hz hn
  have he : Real.exp z.re≤Real.exp 1 := Real.exp_le_exp.mpr hx1
  have hf : Real.exp (-z.re)≤Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hbound : ‖besselSecondScaledRegularState z‖≤2*unitBound*Real.exp 1 := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add he hf) unit_bound_positive.le
    nlinarith only [hu,hm]
  unfold regularSquareKernel
  rw [norm_div,norm_pow,norm_pow,sqrt_norm_cube (Or.inr hz)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (by positivity)

end RWZ.QNMFirstCorrection
