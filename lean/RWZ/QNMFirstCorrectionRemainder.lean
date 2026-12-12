import RWZ.QNMFirstCorrectionWeight
import RWZ.QNMFirstCorrectionProfile
import RWZ.CriticalCollarPotentialODE

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem first_potential_continuous (ell : ℕ) (R : ℝ) : Continuous (firstPotential ell R) := by
  have hroot : Continuous (fun t : ℝ=>besselSecondSqrt (rightPoint t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (bessel_bounds_sqrt_analytic (rightPoint t)
      (Or.inl (by rw [right_point_re];norm_num))).continuousAt.comp (by unfold rightPoint;fun_prop)
  unfold firstPotential
  exact continuous_const.div (hroot.pow 3) (fun t=>pow_ne_zero 3 (Complex.exp_ne_zero _))

theorem first_profile_continuous (ell : ℕ) (s : ℂ) (R : ℝ) :
    Continuous (firstProfile ell s R) :=
  continuous_const.mul (first_potential_continuous ell R)

/-- The next actual Laurent remainder has true L1 size O(1/R) on the
long window. An interval-length bound would give the wrong exponent. -/
theorem actual_remainder_l1 (ell : ℕ) (hell : 2≤ell) :
    ∃B ξ : ℝ,0<B ∧ 0<ξ ∧ ∀(R δ a : ℝ) (s : ℂ),
      1≤R → 0≤δ → δ≤1 → 2*a≤R → ‖s+(R:ℂ)‖≤a →
      (∀t∈window δ R,‖rightPoint t‖<ξ^2*R/2) →
      (∫t in (-δ*R)..(δ*R),‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖)≤64*B/R := by
  obtain ⟨B,ξ,hB,hξ,hb⟩ := actual_profile_remainder ell
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro R δ a s hR hδ hδ1 ha hs hlocal
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hRs : 0<sqrt R := sqrt_pos.mpr hRp
  have hs0 : s≠0 := norm_pos_iff.mp ((show 0<R/2 by linarith).trans_le (critical_collar_frequency_lower ha hs))
  have hc := (critical_collar_coefficient_continuous ell hell hRp hs0).sub (first_profile_continuous ell s R)
  have hbc : -δ*R≤δ*R := by nlinarith only [hδ,hRp]
  have hcoef : 0≤8*B/(R*sqrt R) := by positivity
  have hpoint (t : ℝ) (ht : t∈Icc (-δ*R) (δ*R)) :
      ‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖≤(8*B/(R*sqrt R))*halfWeight t := by
    have hh := hb R a t s hRp ha hs (hlocal t ht)
    have hDp : 0<‖rightPoint t‖ := zero_lt_one.trans_le (right_point_norm_lower t)
    have hsqD : 0<sqrt ‖rightPoint t‖ := sqrt_pos.mpr hDp
    calc
      _≤(4*B/(R*sqrt R))*(1/sqrt ‖rightPoint t‖) := by
        rw [mul_one_div,div_div]
        exact (le_div_iff₀ (mul_pos (mul_pos hRp hRs) hsqD)).mpr
          (by simpa only [mul_comm] using hh)
      _≤(4*B/(R*sqrt R))*(2*halfWeight t) :=
        mul_le_mul_of_nonneg_left (right_point_inverse_half_weight t) (by positivity)
      _=_ := by ring
  have hcont : Continuous (fun t : ℝ=>(8*B/(R*sqrt R))*halfWeight t) :=
    continuous_const.mul half_weight_continuous
  have hInt : (∫t in (-δ*R)..(δ*R),‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖)≤
      ∫t in (-δ*R)..(δ*R),(8*B/(R*sqrt R))*halfWeight t :=
    intervalIntegral.integral_mono_on hbc (hc.norm.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_const_mul] at hInt
  have hT : 0≤δ*R := mul_nonneg hδ hRp.le
  have he : (∫t in (-δ*R)..(δ*R),halfWeight t)=4*(sqrt (1+δ*R)-1) := by
    simpa only [neg_mul] using half_weight_integral hT
  rw [he] at hInt
  have hroot : sqrt (1+δ*R)≤2*sqrt R := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (show 0≤2*sqrt R by positivity)).mp
    rw [sq_sqrt (by linarith : 0≤1+δ*R),mul_pow,sq_sqrt hRp.le]
    have hh := mul_le_mul_of_nonneg_right hδ1 hRp.le
    nlinarith only [hh,hR]
  apply hInt.trans
  calc
    _≤(8*B/(R*sqrt R))*(4*(2*sqrt R)) := mul_le_mul_of_nonneg_left
      (by nlinarith only [hroot]) hcoef
    _=64*B/R := by field_simp;ring

end RWZ.QNMFirstCorrection
