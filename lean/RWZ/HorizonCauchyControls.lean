import RWZ.HorizonCauchyPhysical

namespace RWZ
open Real Set MeasureTheory

/-- Independent known case: every actual geometric Taylor coefficient is one. -/
theorem horizon_geometric_coefficient (n : ℕ) :
    horizonTaylorCoefficient (fun z : ℂ => (1-z)⁻¹) n = 1 := by
  have hp := (hasFPowerSeriesOnBall_inv_one_sub ℂ ℂ).hasFPowerSeriesAt
  rw [formalMultilinearSeries_geometric_eq_ofScalars] at hp
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using horizon_taylor_eq_seriesCoeff hp n

/-- Positive primitive control for a genuine analytic function. -/
theorem horizon_geometric_weighted :
    ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖*sqrt ‖1-z‖*‖(1-z)⁻¹‖ ≤ 2 := by
  intro z hz
  have hn : (1:ℂ)-z ≠ 0 := by
    intro he
    have he' : z = 1 := (sub_eq_zero.mp he).symm
    subst z
    simp at hz
  have hd : 0 < ‖(1:ℂ)-z‖ := norm_pos_iff.mpr hn
  have hb : ‖(1:ℂ)-z‖ ≤ 2 := by
    have ht := norm_sub_le (1:ℂ) z
    norm_num at ht
    linarith
  rw [norm_inv]
  calc
    _ = sqrt ‖(1:ℂ)-z‖ := by field_simp [hd.ne']
    _ ≤ 2 := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
      rw [sq_sqrt hd.le]
      nlinarith

/-- Planted false coefficient decay fails at the exact coefficient n=1. -/
theorem horizon_wrong_geometric_decay_rejected :
    ¬ (∀ n : ℕ, 1 ≤ n →
      ‖horizonTaylorCoefficient (fun z : ℂ => (1-z)⁻¹) n‖ ≤ 1/((n:ℝ)+1)) := by
  intro h
  have hh := h 1 le_rfl
  rw [horizon_geometric_coefficient] at hh
  norm_num at hh

/-- Linear growth cannot be passed off as square-root growth. -/
theorem horizon_linear_exceeds_sqrt (K : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ K*sqrt (n:ℝ) < (n:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((max K 0+1)^2)
  have hm : 0 ≤ max K 0 := le_max_right _ _
  have hK : K ≤ max K 0 := le_max_left _ _
  have hn0 : 0 < (n:ℝ) := by nlinarith [sq_nonneg (max K 0+1)]
  have hnN : 0 < n := by exact_mod_cast hn0
  have hs : K < sqrt (n:ℝ) := by
    nlinarith [sq_sqrt hn0.le, sqrt_nonneg (n:ℝ)]
  refine ⟨n,Nat.succ_le_of_lt hnN,?_⟩
  have ht := mul_lt_mul_of_pos_right hs (sqrt_pos.mpr hn0)
  nlinarith [sq_sqrt hn0.le]

/-- A pole of order two satisfies the WRONG weight-two primitive bound,
but its actual coefficients have linear growth. This rejects planting weight2
in place of weight3/2 in the sharp coefficient bridge. -/
theorem horizon_wrong_weight_two_rejected :
    (∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖^2*‖z/(1-z)^2‖ ≤ 1) ∧
    ¬ (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ‖horizonTaylorCoefficient (fun z : ℂ => z/(1-z)^2) n‖ ≤ K*sqrt (n:ℝ)) := by
  constructor
  · intro z hz
    have hn : (1:ℂ)-z ≠ 0 := by
      intro he
      have he' : z = 1 := (sub_eq_zero.mp he).symm
      subst z
      simp at hz
    rw [norm_div, norm_pow]
    have he : ‖1-z‖^2*(‖z‖/‖1-z‖^2) = ‖z‖ := by
      field_simp [norm_ne_zero_iff.mpr hn]
    rw [he]
    exact hz.le
  · rintro ⟨K,_hK,hb⟩
    obtain ⟨n,hn,hlt⟩ := horizon_linear_exceeds_sqrt K
    have h := hb n hn
    rw [horizon_counterterm_coefficient, Complex.norm_natCast] at h
    exact (not_lt_of_ge h) hlt

#print axioms horizon_angular_integral_le
#print axioms horizon_taylor_cauchy_formula
#print axioms horizon_weighted_taylor_bound
#print axioms horizon_counterterm_coefficient
#print axioms physical_rw_taylor_coefficient_sqrt
#print axioms physical_zerilli_taylor_coefficient_sqrt
#print axioms horizon_wrong_weight_two_rejected

end RWZ
