import RWZ.JostCircleBoundsUP
import RWZ.RightDirectArcBasis

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

noncomputable def jostCircleBank (s : ℂ) : ℝ := rightDirectArcBank (Complex.I*s)

theorem jost_circle_bounds_bank (s : ℂ) :
    (jostCircleBank s = 1 ∨ jostCircleBank s = -1) ∧ 0 ≤ (damping s (jostCircleBank s)).re := by
  constructor
  · exact right_direct_arc_bank_direction _
  · simpa [jostCircleBank,←mul_assoc] using right_direct_arc_bank_damping (Complex.I*s)

/-- Entire-circle ACTUAL horizon and selected actual continued-UP columns.
One fixed-mode constant and index threshold work for ALL finite real X.
This controls columns only; no Green denominator or inverse incidence. -/
theorem jost_circle_bounds_columns (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → ∀ X : ℝ,
        ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤ C*Real.exp (|s.re| * |X|) ∧
        ‖jostCircleUPState p ell (jostCircleBank s) s X‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨H,hH,JH,hbH⟩ := jost_circle_bounds_horizon p ell hell
  obtain ⟨U,hU,JU,hbU⟩ := jost_circle_bounds_UP p ell hell
  refine ⟨H+U,by linarith,max JH JU,?_⟩
  intro j hj s hs X
  have htH := hbH j ((le_max_left _ _).trans hj) s hs X
  have htU := hbU j ((le_max_right _ _).trans hj) s hs (jostCircleBank s)
    (jost_circle_bounds_bank s).1 (jost_circle_bounds_bank s).2 X
  exact ⟨htH.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le),
    htU.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩

theorem jost_circle_bounds_all_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → ∀ X : ℝ,
        ‖canonicalHorizon (horizonArcExpansion p ell hell) s X‖ ≤ C*Real.exp (|s.re| * |X|) ∧
        ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s‖ ≤ C*Real.exp (|s.re| * |X|) ∧
        ‖ContinuedUP.value p ell (jostCircleBank s) s X‖ ≤ C*Real.exp (|s.re| * |X|) ∧
        ‖deriv (ContinuedUP.value p ell (jostCircleBank s) s) X/s‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨C,hC,J0,hb⟩ := jost_circle_bounds_columns p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro j hj s hs X
  have ht := hb j hj s hs X
  rw [ContinuedUP.value_derivative p ell hell (jostCircleBank s) s]
  exact ⟨(norm_fst_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht.1,
    (norm_snd_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht.1,
    (norm_fst_le (jostCircleUPState p ell (jostCircleBank s) s X)).trans ht.2,
    (norm_snd_le (jostCircleUPState p ell (jostCircleBank s) s X)).trans ht.2⟩

end RWZ
