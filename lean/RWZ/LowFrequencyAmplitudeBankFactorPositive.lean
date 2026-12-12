import RWZ.LowFrequencyAmplitudeBank

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_factor_static_horizon_positive (p : Parity) (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    0<staticInfinityHorizon p ell X :=
  lt_of_lt_of_le (pow_pos (lt_trans zero_lt_one (exterior_rho_gt_one X)) _)
    (static_infinity_horizon_ge_cube p ell hell X)

/-- Positivity of the SAME actual decaying static mode at every finite
real point, from its already proved reduction-of-order integral. -/
theorem low_frequency_amplitude_factor_static_UP_positive (p : Parity) (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    0<staticInfinityMode p ell X := by
  have hp (y : ℝ) : 0<staticInfinityHorizon p ell y :=
    low_frequency_amplitude_factor_static_horizon_positive p ell hell y
  have hs : Function.support (fun y : ℝ => (staticInfinityHorizon p ell y^2)⁻¹)=univ := by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact inv_ne_zero (pow_ne_zero _ (hp y).ne')
  have ht : 0<staticInfinityTail (staticInfinityHorizon p ell) X := by
    apply (integral_pos_iff_support_of_nonneg (fun y => inv_nonneg.mpr (sq_nonneg _))
      (static_infinity_actual_tail_finite p ell hell X)).mpr
    rw [hs]
    simp
  exact mul_pos (mul_pos (static_infinity_normalization_positive ell) (hp X)) ht

end RWZ
