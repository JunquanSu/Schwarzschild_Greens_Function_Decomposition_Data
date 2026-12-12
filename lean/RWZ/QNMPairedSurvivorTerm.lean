import RWZ.QNMPairedSurvivorPhase

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Elementary unscaling instrument. A half-order survivor at a strict
earlier time defeats the exponentially small scaling, without an endpoint
claim or an inferred lower bound from a big-O upper estimate. -/
theorem strict_early_unscale {R a c : ℝ} {z : ℂ}
    (hR : 1≤R) (ha : 0<a)
    (hl : c/Real.sqrt R≤R*Real.exp (-(a*R))*‖z‖) : c*a^2/4≤‖z‖ := by
  have hRp : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hs : 0<Real.sqrt R := Real.sqrt_pos.mpr hRp
  have hsR : Real.sqrt R≤R := by
    have h := Real.sqrt_le_sqrt hR
    have he := Real.sq_sqrt hRp.le
    norm_num at h
    nlinarith
  have hx : 0≤a*R/2 := by positivity
  have he : (a*R/2)^2≤Real.exp (a*R) := by
    have h := Real.add_one_le_exp (a*R/2)
    have ht : a*R/2≤Real.exp (a*R/2) := by linarith
    have hh := pow_le_pow_left₀ hx ht 2
    simp only [pow_two] at hh
    rw [←Real.exp_add] at hh
    convert hh using 1 <;> ring
  have hP : (a^2/4)*(R*Real.sqrt R*Real.exp (-(a*R)))≤1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hmul := mul_le_mul_of_nonneg_left hsR (by positivity : 0≤a^2*R/4)
    nlinarith
  have h0 : c≤R*Real.sqrt R*Real.exp (-(a*R))*‖z‖ := by
    have h := (div_le_iff₀ hs).mp hl
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : 0≤a^2/4)
  have h2 := mul_le_mul_of_nonneg_right hP (norm_nonneg z)
  nlinarith

end RWZ.QNMPairedSurvivor
