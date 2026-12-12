import RWZ.StaticInfinityPhysical
import RWZ.StaticInfinityAsymptotic

namespace RWZ
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def staticInfinityLeading (ell : ℕ) : ℝ := (staticRWHorizonPolynomial ell).leadingCoeff

theorem static_infinity_leading_positive (ell : ℕ) : 0 < staticInfinityLeading ell := by
  unfold staticInfinityLeading staticRWHorizonPolynomial
  rw [static_rw_polynomial_leading]
  exact_mod_cast Nat.choose_pos (show ell-2 ≤ 2*(ell-2)+4 by omega)

theorem static_infinity_leading_factorial (ell : ℕ) (hell : 2 ≤ ell) :
    staticInfinityLeading ell = ((2*ell).factorial:ℝ)/
      (((ell-2).factorial:ℝ)*((ell+2).factorial:ℝ)) := static_rw_horizon_leading ell hell

theorem static_infinity_polynomial_limit (P : ℝ[X]) (n : ℕ) (hP : P ≠ 0) (hdeg : P.natDegree = n) :
    Tendsto (fun x => P.eval (exteriorRho x)/exteriorRho x^n) atTop (𝓝 P.leadingCoeff) := by
  have hd : P.degree = (X^n:ℝ[X]).degree := by rw [degree_eq_natDegree hP,hdeg,degree_X_pow]
  have h := (P.div_tendsto_leadingCoeff_div_of_degree_eq (X^n) hd).comp exterior_rho_infinity_limit
  simpa only [eval_pow,eval_X,leadingCoeff_X_pow,div_one,Function.comp_def] using h

theorem static_infinity_rw_leading (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => staticInfinityHorizon .axial ell x/exteriorRho x^(ell+1)) atTop
      (𝓝 (staticInfinityLeading ell)) := by
  apply static_infinity_polynomial_limit
  · exact leadingCoeff_ne_zero.mp (ne_of_gt (static_infinity_leading_positive ell))
  · change (staticRWPolynomial (ell-2)).natDegree = _
    rw [static_rw_polynomial_degree]
    omega

theorem static_infinity_rw_first_formula (ell : ℕ) (x : ℝ) :
    deriv (staticInfinityHorizon .axial ell) x =
      (staticRWHorizonPolynomial ell).derivative.eval (exteriorRho x)*((exteriorRho x-1)/exteriorRho x) :=
  ((Polynomial.hasDerivAt _ _).comp x (exterior_rho_derivative x)).deriv

theorem static_infinity_rw_first_leading (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => deriv (staticInfinityHorizon .axial ell) x/exteriorRho x^ell) atTop
      (𝓝 (((ell:ℝ)+1)*staticInfinityLeading ell)) := by
  let P := staticRWHorizonPolynomial ell
  have hdeg : P.natDegree = ell+1 := by
    change (staticRWPolynomial (ell-2)).natDegree = _
    rw [static_rw_polynomial_degree]
    omega
  have hdd : P.derivative.degree = (ell:WithBot ℕ) := by
    rw [degree_derivative_eq P (by rw [hdeg]; omega),hdeg,Nat.add_sub_cancel]
  have hdn : P.derivative.natDegree = ell := natDegree_eq_of_degree_eq_some hdd
  have hd0 : P.derivative ≠ 0 := by
    intro he
    simp [he] at hdd
  have hl : P.derivative.leadingCoeff = ((ell:ℝ)+1)*staticInfinityLeading ell := by
    rw [←coeff_natDegree,hdn,coeff_derivative,←hdeg,coeff_natDegree]
    dsimp [P,staticInfinityLeading]
    push_cast
    ring
  have h := (static_infinity_polynomial_limit P.derivative ell hd0 hdn).mul static_infinity_rho_first_limit
  rw [hl,mul_one] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [static_infinity_rw_first_formula]
  dsimp [P]
  ring

theorem static_infinity_polar_formula (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    staticInfinityHorizon .polar ell x =
      (deriv (staticInfinityHorizon .axial ell) x+
        darbouxU (multipoleL ell) (exteriorZ x)*staticInfinityHorizon .axial ell x)/
          darbouxGamma (multipoleL ell) := by
  rw [static_infinity_rw_first_formula]
  unfold staticInfinityHorizon staticPolarRadius
  rw [static_polar_u_radius (multipole_L_bound ell hell) (exterior_rho_gt_one x)]
  rfl

theorem static_infinity_polar_leading (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => staticInfinityHorizon .polar ell x/exteriorRho x^(ell+1)) atTop
      (𝓝 (staticInfinityLeading ell)) := by
  have hL := multipole_L_bound ell hell
  have hg := (static_polar_gamma_positive hL).ne'
  have hd := (static_infinity_rw_first_leading ell hell).mul (static_infinity_rho_inv_limit 1 (by decide))
  have hu := (physical_darboux_endpoint_limits hL).2
  have h := (hd.add (hu.mul (static_infinity_rw_leading ell hell))).div_const (darbouxGamma (multipoleL ell))
  simp only [mul_zero,zero_add,mul_div_cancel_left₀ _ hg] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [static_infinity_polar_formula ell hell x,pow_one,pow_succ]
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  field_simp [hr,hg]
  <;> ring <;> simp

theorem static_infinity_polar_first_formula (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    deriv (staticInfinityHorizon .polar ell) x =
      ((darbouxU (multipoleL ell) (exteriorZ x)^2-darbouxGamma (multipoleL ell)^2)*
        staticInfinityHorizon .axial ell x+
        darbouxU (multipoleL ell) (exteriorZ x)*deriv (staticInfinityHorizon .axial ell) x)/
        darbouxGamma (multipoleL ell) := by
  have hL := multipole_L_bound ell hell
  have he : staticInfinityHorizon .polar ell = fun y =>
      (deriv (staticInfinityHorizon .axial ell) y+
        darbouxU (multipoleL ell) (exteriorZ y)*staticInfinityHorizon .axial ell y)/
        darbouxGamma (multipoleL ell) := funext (static_infinity_polar_formula ell hell)
  rw [he]
  have hd := (((static_infinity_horizon_state .axial ell hell).2 x).add
    ((physical_darboux_derivative hL x).mul
      (((static_infinity_horizon_state .axial ell hell).1 x).hasDerivAt))).div_const (darbouxGamma (multipoleL ell))
  simp only [physicalPotential] at hd
  rw [hd.deriv]
  have hf := (physical_darboux_factorization hL x).1
  rw [(physical_darboux_derivative hL x).deriv] at hf
  change physicalRW (multipoleL ell) x = _ at hf
  rw [hf]
  ring

theorem static_infinity_u_weighted_limit {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun x => exteriorRho x*(darbouxU L (exteriorZ x)-darbouxGamma L)) atTop (𝓝 0) := by
  have hz := exterior_z_infinity_limit
  have h := ((hz.const_mul 3).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hz)).div
    ((tendsto_const_nhds (x:=L-2)).add (hz.const_mul 3)) (show L-2+3*0 ≠ 0 by linarith)
  norm_num only [zero_mul,mul_zero,one_mul,zero_div,sub_zero,add_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  have hzprod : exteriorRho x*exteriorZ x = 1 := by simp [exteriorZ,hr]
  change 3*exteriorZ x*(1-exteriorZ x)/(L-2+3*exteriorZ x) = _
  calc
    _ = (exteriorRho x*exteriorZ x)*(3*exteriorZ x*(1-exteriorZ x)/(L-2+3*exteriorZ x)) := by rw [hzprod,one_mul]
    _ = exteriorRho x*(3*exteriorZ x^2*(1-exteriorZ x)/(L-2+3*exteriorZ x)) := by ring
    _ = _ := by unfold darbouxU; ring

theorem static_infinity_polar_first_leading (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => deriv (staticInfinityHorizon .polar ell) x/exteriorRho x^ell) atTop
      (𝓝 (((ell:ℝ)+1)*staticInfinityLeading ell)) := by
  have hL := multipole_L_bound ell hell
  have hg := (static_polar_gamma_positive hL).ne'
  have hu := (physical_darboux_endpoint_limits hL).2
  have hw := (static_infinity_u_weighted_limit hL).mul (hu.add_const (darbouxGamma (multipoleL ell)))
  have h := ((hw.mul (static_infinity_rw_leading ell hell)).add
    (hu.mul (static_infinity_rw_first_leading ell hell))).div_const (darbouxGamma (multipoleL ell))
  simp only [zero_mul,zero_add,mul_div_cancel_left₀ _ hg] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [static_infinity_polar_first_formula ell hell x,pow_succ]
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  field_simp
  <;> ring

theorem static_infinity_horizon_leading (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => staticInfinityHorizon p ell x/exteriorRho x^(ell+1)) atTop
      (𝓝 (staticInfinityLeading ell)) := by
  cases p
  · exact static_infinity_rw_leading ell hell
  · exact static_infinity_polar_leading ell hell

theorem static_infinity_horizon_first_leading (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => deriv (staticInfinityHorizon p ell) x/exteriorRho x^ell) atTop
      (𝓝 (((ell:ℝ)+1)*staticInfinityLeading ell)) := by
  cases p
  · exact static_infinity_rw_first_leading ell hell
  · exact static_infinity_polar_first_leading ell hell

end RWZ
