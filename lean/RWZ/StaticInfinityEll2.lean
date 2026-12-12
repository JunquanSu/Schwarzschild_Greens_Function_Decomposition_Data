import RWZ.StaticInfinity
import RWZ.StaticHorizonControls

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000

/-- All four finite subtraction coefficients are explicit. -/
noncomputable def staticInfinityEll2Bracket (r : ℝ) : ℝ :=
  Real.log (r/(r-1))-r⁻¹-(r^2)⁻¹/2-(r^3)⁻¹/3-(r^4)⁻¹/4

noncomputable def staticInfinityEll2Radius (r : ℝ) : ℝ :=
  5*r^3*staticInfinityEll2Bracket r

theorem static_infinity_ell2_bracket_derivative (r : ℝ) (hr : 1 < r) :
    HasDerivAt staticInfinityEll2Bracket (-1/(r^5*(r-1))) r := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r-1 ≠ 0 := by linarith
  have hd := (((((hasDerivAt_id r).div ((hasDerivAt_id r).sub_const 1) hr1).log
    (div_ne_zero hr0 hr1)).sub ((hasDerivAt_id r).inv hr0)).sub
      (((hasDerivAt_id r).pow 2).inv (pow_ne_zero _ hr0) |>.div_const 2)).sub
      (((hasDerivAt_id r).pow 3).inv (pow_ne_zero _ hr0) |>.div_const 3) |>.sub
      (((hasDerivAt_id r).pow 4).inv (pow_ne_zero _ hr0) |>.div_const 4)
  convert hd using 1
  field_simp
  <;> ring

theorem static_infinity_ell2_bracket_state (x : ℝ) :
    HasDerivAt (fun y => staticInfinityEll2Bracket (exteriorRho y))
      (-(exteriorRho x^6)⁻¹) x := by
  have hr := exterior_rho_gt_one x
  have hr0 : exteriorRho x ≠ 0 := by linarith
  have hr1 : exteriorRho x-1 ≠ 0 := by linarith
  have hd := (static_infinity_ell2_bracket_derivative _ hr).comp x (exterior_rho_derivative x)
  convert hd using 1
  field_simp [hr0,hr1]
  <;> ring

/-- Exact W sign of the supplied logarithmic infinity candidate. -/
theorem static_infinity_ell2_candidate_wronskian (x : ℝ) :
    exteriorRho x^3 * deriv (fun y => staticInfinityEll2Radius (exteriorRho y)) x -
      staticInfinityEll2Radius (exteriorRho x) * deriv (fun y => exteriorRho y^3) x = -5 := by
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  have hP := (exterior_rho_derivative x).pow 3
  have hu := (hP.const_mul 5).mul (static_infinity_ell2_bracket_state x)
  rw [show deriv (fun y => staticInfinityEll2Radius (exteriorRho y)) x = _ from hu.deriv,
    hP.deriv]
  dsimp [staticInfinityEll2Radius]
  field_simp
  <;> ring

theorem static_infinity_ell2_bracket_limit :
    Tendsto (fun x => staticInfinityEll2Bracket (exteriorRho x)) atTop (𝓝 0) := by
  have hi := static_infinity_rho_inv_limit 1 (by decide)
  simp only [pow_one] at hi
  have hd := (tendsto_const_nhds (x:=(1:ℝ))).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub hi) (by norm_num : (1:ℝ)-0 ≠ 0)
  norm_num only [sub_zero,div_one] at hd
  have hlog := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hd
  simp only [Real.log_one] at hlog
  have h := (((hlog.sub hi).sub ((static_infinity_rho_inv_limit 2 (by decide)).div_const 2)).sub
    ((static_infinity_rho_inv_limit 3 (by decide)).div_const 3)).sub
    ((static_infinity_rho_inv_limit 4 (by decide)).div_const 4)
  norm_num only [sub_zero,zero_div] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp [staticInfinityEll2Bracket]
  have hr : exteriorRho x ≠ 0 := ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one x))
  congr 4
  field_simp

theorem static_infinity_ell2_actual_tail (x : ℝ) :
    staticInfinityTail (staticInfinityHorizon .axial 2) x = staticInfinityEll2Bracket (exteriorRho x) := by
  have hd (y : ℝ) : HasDerivAt (fun t => -staticInfinityEll2Bracket (exteriorRho t))
      ((exteriorRho y^6)⁻¹) y := by
    simpa only [neg_neg] using (static_infinity_ell2_bracket_state y).neg
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hd y)
    (static_infinity_rho_cube_tail x) static_infinity_ell2_bracket_limit.neg
  simpa only [staticInfinityTail,staticInfinityHorizon,static_horizon_ell2_polynomial,
    Polynomial.eval_pow,Polynomial.eval_X,←pow_mul,neg_zero,zero_sub,neg_neg] using hh

theorem static_infinity_ell2_normalization : staticInfinityNormalization 2 = 5 := by
  norm_num [staticInfinityNormalization,staticInfinityLeading,static_horizon_ell2_polynomial]

theorem static_infinity_ell2_actual_mode (x : ℝ) :
    staticInfinityMode .axial 2 x = staticInfinityEll2Radius (exteriorRho x) := by
  unfold staticInfinityMode staticInfinityField staticInfinityEll2Radius
  rw [static_infinity_ell2_actual_tail,static_infinity_ell2_normalization]
  simp only [staticInfinityHorizon,static_horizon_ell2_polynomial,Polynomial.eval_pow,Polynomial.eval_X]

theorem static_infinity_ell2_actual_wronskian (x : ℝ) :
    staticInfinityHorizon .axial 2 x*deriv (staticInfinityMode .axial 2) x-
      staticInfinityMode .axial 2 x*deriv (staticInfinityHorizon .axial 2) x = -5 := by
  simpa only [static_infinity_ell2_normalization] using static_infinity_actual_wronskian .axial 2 (by norm_num) x

end RWZ
