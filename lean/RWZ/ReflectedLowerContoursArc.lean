import RWZ.ReflectedLowerContoursDensity

namespace RWZ.ReflectedLowerContours
open Set Filter Metric Real Complex MeasureTheory ExteriorJost intervalIntegral
open scoped Topology

/-- Actual strict right reflected lower arc, either parity and BOTH
physical banks on the same common sequence. No reflection limit,
inverse/source/nonzero or desired arc bound is supplied by the caller. -/
theorem actual_right_lower_arc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : 0<X) (hY : 0<Y) (hT : |X|+|Y|<T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (rightDensity p ell hell n T X Y) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖rightDensity p ell hell n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, rightDensity p ell hell n T X Y θ) atTop (𝓝 0) := by
  obtain ⟨_C,_hC,hF⟩ := actual_RWZ_full_lower_arc_bound p ell hell T X Y hT
  have hgap : |X-Y|<T := lt_of_le_of_lt (by simpa using abs_sub_le X 0 Y) hT
  exact absolute_arc_of_full_sub_direct (hF.mono fun n hn=>hn.1)
    (Eventually.of_forall fun n=>right_direct_arc_density_integrable p ell hell X Y hX hY
      (Or.inr rfl : (-1:ℝ)=1∨(-1:ℝ)= -1) n T)
    (right_density_full_sub_direct p ell hell T X Y hX hY)
    (actual_RWZ_full_lower_arc_vanishes p ell hell T X Y hT).1
    (right_direct_arc_lower_absolute_vanishes p ell hell T X Y hX hY hgap)

/-- Actual strict left reflected lower arc from the genuine continued UP
in the existing B/A horizon split, not an LHP use of horizonUpperUP. -/
theorem actual_left_lower_arc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hT : |X|+|Y|<T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (leftDensity p ell hell n T X Y) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖leftDensity p ell hell n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, leftDensity p ell hell n T X Y θ) atTop (𝓝 0) := by
  obtain ⟨_C,_hC,hF⟩ := actual_RWZ_full_lower_arc_bound p ell hell T X Y hT
  have hgap : max |X-Y| (X+Y)<T := by
    apply max_lt
    · exact lt_of_le_of_lt (by simpa using abs_sub_le X 0 Y) hT
    · exact lt_of_le_of_lt (add_le_add (le_abs_self X) (le_abs_self Y)) hT
  have hD := horizon_lower_left_direct_arc (horizonArcExpansion p ell hell)
    (horizonArcPotentialSeries p ell) (horizon_arc_input_analytic p ell hell)
    (horizon_arc_input_coefficients p ell hell) (horizon_state_bounds_expansion_integrable p ell hell)
    T X Y hgap
  exact absolute_arc_of_full_sub_direct (hF.mono fun n hn=>hn.1) hD.1
    (left_density_full_sub_direct p ell hell T X Y)
    (actual_RWZ_full_lower_arc_vanishes p ell hell T X Y hT).1 hD.2.1

theorem actual_right_strict_lower_arc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : 0<X) (hY : 0<Y) (hT : X+Y<T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (rightDensity p ell hell n T X Y) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖rightDensity p ell hell n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, rightDensity p ell hell n T X Y θ) atTop (𝓝 0) :=
  actual_right_lower_arc p ell hell T X Y hX hY (by rwa [abs_of_pos hX,abs_of_pos hY])

theorem actual_left_strict_lower_arc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : X<0) (hY : Y<0) (hT : -(X+Y)<T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (leftDensity p ell hell n T X Y) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖leftDensity p ell hell n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, leftDensity p ell hell n T X Y θ) atTop (𝓝 0) :=
  actual_left_lower_arc p ell hell T X Y (by rw [abs_of_neg hX,abs_of_neg hY]; linarith)

end RWZ.ReflectedLowerContours
