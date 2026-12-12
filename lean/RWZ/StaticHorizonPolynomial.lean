import RWZ.StaticHorizonUniqueness
import RWZ.Darboux
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace RWZ
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def staticHorizonWave (P : ℝ[X]) (x : ℝ) : ℂ := ((P.eval (exteriorRho x):ℝ):ℂ)

theorem static_horizon_radial_algebra (r L a b c : ℝ) (hr : r ≠ 0)
    (hc : r^2*(r-1)*c+r*b-(L*r-3)*a = 0) :
    c*((r-1)/r)^2+b*(((r-1)/r)/r^2) = rwPotential L r⁻¹*a := by
  apply sub_eq_zero.mp
  calc
    _ = ((r-1)/r^4)*(r^2*(r-1)*c+r*b-(L*r-3)*a) := by
      unfold rwPotential
      field_simp [hr]
      <;> ring
    _ = 0 := by rw [hc,mul_zero]

theorem static_horizon_wave_derivative (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (staticHorizonWave P)
      ((P.derivative.eval (exteriorRho x)*((exteriorRho x-1)/exteriorRho x):ℝ):ℂ) x := by
  exact ((P.hasDerivAt (exteriorRho x)).comp x (exterior_rho_derivative x)).ofReal_comp

theorem static_horizon_wave_ode (P : ℝ[X]) (L : ℝ)
    (hc : ∀ r : ℝ, 1 < r → r^2*(r-1)*P.derivative.derivative.eval r+
      r*P.derivative.eval r-(L*r-3)*P.eval r = 0) (x : ℝ) :
    HasDerivAt (deriv (staticHorizonWave P)) ((physicalRW L x:ℂ)*staticHorizonWave P x) x := by
  let v := fun y => (exteriorRho y-1)/exteriorRho y
  have hv (y : ℝ) : HasDerivAt v (v y/(exteriorRho y)^2) y := by
    have hn : exteriorRho y ≠ 0 := ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one y))
    convert ((exterior_rho_derivative y).sub_const 1).div (exterior_rho_derivative y) hn using 1
    dsimp [v]
    field_simp [hn]
    <;> ring
  have hj (y : ℝ) : HasDerivAt (fun z => P.derivative.eval (exteriorRho z)*v z)
      (physicalRW L y*P.eval (exteriorRho y)) y := by
    have h := ((P.derivative.hasDerivAt (exteriorRho y)).comp y (exterior_rho_derivative y)).mul (hv y)
    convert h using 1
    dsimp [v]
    symm
    calc
      _ = P.derivative.derivative.eval (exteriorRho y)*((exteriorRho y-1)/exteriorRho y)^2+
          P.derivative.eval (exteriorRho y)*(((exteriorRho y-1)/exteriorRho y)/(exteriorRho y)^2) := by ring
      _ = _ := static_horizon_radial_algebra _ _ _ _ _
        (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one y))) (hc _ (exterior_rho_gt_one y))
  have hd : deriv (staticHorizonWave P) = fun y => ((P.derivative.eval (exteriorRho y)*v y:ℝ):ℂ) :=
    funext (fun y => (static_horizon_wave_derivative P y).deriv)
  rw [hd]
  simpa only [Complex.ofReal_mul] using (hj x).ofReal_comp

theorem static_horizon_wave_unit_state (P : ℝ[X]) (hP : P.eval 1 = 1) :
    Tendsto (staticHorizonWave P) atBot (𝓝 1) ∧
    Tendsto (deriv (staticHorizonWave P)) atBot (𝓝 0) := by
  have hr := exterior_rho_horizon_limit
  have hp := P.differentiable.continuous.continuousAt.tendsto.comp hr
  rw [hP] at hp
  have h0 : Tendsto (fun y => (exteriorRho y-1)/exteriorRho y) atBot (𝓝 0) := by
    simpa using (hr.sub_const 1).div hr one_ne_zero
  have hdp := (P.derivative.differentiable.continuous.continuousAt.tendsto.comp hr).mul h0
  simp only [mul_zero] at hdp
  constructor
  · exact (Complex.continuous_ofReal.tendsto 1).comp hp
  · have h := (Complex.continuous_ofReal.tendsto 0).comp hdp
    apply h.congr'
    exact Eventually.of_forall (fun y => (static_horizon_wave_derivative P y).deriv.symm)

/-- Concrete polynomial ODE/unit/nonzero facts suffice for actual canonical
matching. No matching, continuation, or origin-strength premise is supplied. -/
theorem static_horizon_polynomial_eq_canonical (P : ℝ[X]) (L : ℝ)
    (hc : ∀ r : ℝ, 1 < r → r^2*(r-1)*P.derivative.derivative.eval r+
      r*P.derivative.eval r-(L*r-3)*P.eval r = 0)
    (hP : P.eval 1 = 1) (hn : ∀ r : ℝ, 1 < r → P.eval r ≠ 0) :
    canonicalHorizon (physicalRWExpansion L) 0 = staticHorizonWave P := by
  apply static_horizon_zero_unique
  · intro x; exact (static_horizon_wave_derivative P x).differentiableAt.hasDerivAt
  · exact static_horizon_wave_ode P L hc
  · exact (static_horizon_wave_unit_state P hP).1
  · exact (static_horizon_wave_unit_state P hP).2
  · intro x
    unfold staticHorizonWave
    exact_mod_cast hn _ (exterior_rho_gt_one x)

theorem static_horizon_ell2_canonical :
    canonicalHorizon (physicalRWExpansion 6) 0 = fun x => (((exteriorRho x)^3:ℝ):ℂ) := by
  have h := static_horizon_polynomial_eq_canonical (X^3) 6
    (by intro r _; norm_num; ring) (by norm_num)
    (by intro r hr; simpa using pow_ne_zero 3 (ne_of_gt (lt_trans zero_lt_one hr)))
  funext x
  simpa only [staticHorizonWave,eval_pow,eval_X] using congrFun h x

end RWZ
