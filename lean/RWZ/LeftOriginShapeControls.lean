import RWZ.LeftOriginShapeMixed

namespace RWZ.LeftOriginShape
open Set Filter Complex HorizonOriginDirect
open scoped Topology Interval

theorem actual_raw_mixed_not_zero_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ¬Tendsto (rawMixedRect p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  intro h
  exact (div_ne_zero (actual_source_product_nonzero p ell hell X Y) (by norm_num))
    (tendsto_nhds_unique (actual_raw_mixed_rectangle_limit p ell hell T X Y) h)

theorem actual_raw_mixed_not_reversed_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ¬Tendsto (rawMixedRect p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 (-sourceProduct p ell X Y/2)) := by
  intro h
  have he := tendsto_nhds_unique (actual_raw_mixed_rectangle_limit p ell hell T X Y) h
  have hz : sourceProduct p ell X Y=0 := by linear_combination he
  exact actual_source_product_nonzero p ell hell X Y hz

theorem known_upper_pole_not_counterclockwise : rectArc (fun k : ℂ=>1/k) 1 1≠I*(Real.pi:ℂ) := by
  intro h
  have he := (rectangle_inverse_integral (η:=1) (ε:=1) (Or.inl rfl) (by norm_num)).2
  rw [he] at h
  have hi := congrArg Complex.im h
  norm_num [Complex.mul_im] at hi
  linarith [Real.pi_pos]

end RWZ.LeftOriginShape
