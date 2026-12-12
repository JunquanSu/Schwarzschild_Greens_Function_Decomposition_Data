import RWZ.GeneralASPrimitiveFormula
import RWZ.SpecialFrequencyCHIntegral

namespace RWZ
open Filter Set MeasureTheory
open scoped Topology

theorem as_pole_negative {L : ℝ} (hL : 6 ≤ L) : asPole L < 0 := by
  unfold asPole
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

theorem as_exponential_tortoise (N : ℕ) (X : ℝ) :
    Real.exp ((N:ℝ)*X) = Real.exp ((N:ℝ)*exteriorRho X)*(exteriorRho X-1)^N := by
  conv_lhs => rw [← exterior_inverse X]
  rw [tortoise,mul_add,Real.exp_add]
  simp only [Real.exp_nat_mul]
  rw [Real.exp_log (by have := exterior_rho_gt_one X; linarith)]

theorem as_radial_density_pullback {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) (X : ℝ) :
    asRadialDensity L N (exteriorRho X)*((exteriorRho X-1)/exteriorRho X) =
      chDensity L X := by
  have hb : L-2 ≠ 0 := by linarith
  have hr : exteriorRho X ≠ 0 := by have := exterior_rho_gt_one X; linarith
  have hf : 2*darbouxGamma L=(N:ℝ) := by dsimp [darbouxGamma]; linarith
  have hp : (exteriorRho X-1)^N=(exteriorRho X-1)^(N-1)*(exteriorRho X-1) := by
    rw [← pow_succ]; congr 1; omega
  rw [ch_density_expression hL,hf,as_exponential_tortoise,hp]
  dsimp [asRadialDensity,asPole,exteriorZ]
  have hd : L-2+3*(exteriorRho X)⁻¹ = ((L-2)*exteriorRho X+3)/exteriorRho X := by
    field_simp
    <;> ring
  have hden : (L-2)^2*(exteriorRho X- -3/(L-2))^2 = ((L-2)*exteriorRho X+3)^2 := by
    field_simp
    <;> ring
  have hbr : (L-2)*exteriorRho X+3 ≠ 0 := by
    have := exterior_rho_gt_one X
    nlinarith
  rw [hd,hden]
  field_simp
  <;> ring

theorem as_actual_composed_derivative {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) (X : ℝ) :
    HasDerivAt (fun Y => asOmega L N (exteriorRho Y)) (chDensity L X) X := by
  have hr : exteriorRho X ≠ asPole L := by
    have := exterior_rho_gt_one X
    have := as_pole_negative hL
    linarith
  simpa only [as_radial_density_pullback hL N hN hfreq X] using
    (as_omega_derivative hL N hN hfreq _ hr).comp X (exterior_rho_derivative X)

theorem as_omega_horizon_limit {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) :
    Tendsto (fun X => asOmega L N (exteriorRho X)) atBot (𝓝 (asOmega L N 1)) := by
  have hr : (1:ℝ) ≠ asPole L := by have := as_pole_negative hL; linarith
  exact (as_omega_derivative hL N hN hfreq 1 hr).continuousAt.tendsto.comp
    exterior_rho_horizon_limit

/-- The actual improper CH quadrature, not an assumed elementary matching. -/
theorem as_actual_quadrature {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) (X : ℝ) :
    chIntegral L X = asOmega L N (exteriorRho X)-asOmega L N 1 := by
  exact integral_Iic_of_hasDerivAt_of_tendsto'
    (fun Y (_ : Y ∈ Iic X) => as_actual_composed_derivative hL N hN hfreq Y)
    (ch_density_integrable hL X) (as_omega_horizon_limit hL N hN hfreq)

theorem as_integer_ell_actual_quadrature (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    chIntegral (multipoleL ell) X =
      asOmega (multipoleL ell) (removableASIndex ell) (exteriorRho X)-
        asOmega (multipoleL ell) (removableASIndex ell) 1 :=
  as_actual_quadrature (multipole_L_bound ell hell) _ (as_actual_index_ge_two ell hell)
    (as_actual_index_relation ell) X

end RWZ
