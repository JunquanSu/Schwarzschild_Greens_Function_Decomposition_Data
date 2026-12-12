import RWZ.SpectralContourCompletionRectangleState
import RWZ.SpectralContourCompletionRectangleIncidence

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ExteriorJost
open scoped Topology

/-- Actual full Green on the LOWER rectangular outer boundary, BOTH
physical banks/parities and EVERY finite real source/observer pair.
Neither W, incidence, state normalization nor a circle estimate is input. -/
theorem rectangle_full_green_bound (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ (C A : ℝ),0<C ∧ 1≤A ∧ ∀ (n : ℕ) (σ : ℝ) (k : ℂ),
      (σ=1 ∨ σ= -1) → k.im≤0 → 0≤σ*k.re →
      (|k.re|=goodRadius n ∨ k.im= -goodRadius n) → A≤goodRadius n →
      ∀ X Y : ℝ,ContinuedUP.fullW p ell hell σ (-I*k)≠0 ∧
        ‖ContinuedUP.green p ell hell σ (-I*k) X Y‖≤
          C/goodRadius n*Real.exp (|k.im| * (|X|+|Y|)) := by
  obtain ⟨H,AH,hH,hAH,hHor⟩ := rectangle_horizon_state p ell hell
  obtain ⟨U,hU,hUP⟩ := jost_circle_bounds_UP_physical p ell hell
  obtain ⟨AI,hAI,hInc⟩ := rectangle_incidence p ell hell
  let C := 2*H*U
  let A := max AH AI
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,A,hC,hAH.trans (le_max_left _ _),?_⟩
  intro n σ k hσ hi hr hside hlarge X Y
  let s := -I*k
  have hrect : RectangleFrequency n s := rectangle_frequency_from_k n hi hside
  have hs0 := rectangle_frequency_nonzero n hrect
  have hsn : ‖s‖=‖k‖ := by simp [s,norm_mul]
  have hkn : goodRadius n≤‖k‖ := by simpa only [hsn] using rectangle_frequency_norm n hrect
  have hHn : AH≤goodRadius n := (le_max_left _ _).trans hlarge
  have hIn : AI≤goodRadius n := (le_max_right _ _).trans hlarge
  have hR : 1≤‖s‖ := hAH.trans (hHn.trans (rectangle_frequency_norm n hrect))
  have hsep := hInc n σ k hσ hi hr hside hIn
  have hW := actual_fullW_circle_from_separation p ell hell σ hs0 hsep.1
  have hd : 0≤(damping s σ).re := by
    rw [show (damping s σ).re=σ*k.re by exact right_direct_arc_damping_re k σ]
    exact hr
  have hHstate := hHor n s hrect hHn (min X Y)
  have hHS := (norm_fst_le (horizonFloquetCanonicalState p ell hell s s (min X Y))).trans hHstate
  change ‖canonicalHorizon (horizonArcExpansion p ell hell) s (min X Y)‖≤_ at hHS
  rw [←common_circle_incoming_arc_identity] at hHS
  have hUstate := hUP s hR σ hσ hd (max X Y)
  have hUS := (norm_fst_le (jostCircleUPState p ell σ s (max X Y))).trans hUstate
  refine ⟨hW.2.1,?_⟩
  change ‖ContinuedUP.green p ell hell σ s X Y‖≤_
  rw [ContinuedUP.green_quotient,div_eq_mul_inv,norm_mul,norm_mul]
  calc
    _≤(H*Real.exp (|s.re| * |min X Y|))*(U*Real.exp (|s.re| * |max X Y|))*(2/‖s‖) :=
      mul_le_mul (mul_le_mul hHS hUS (norm_nonneg _) (by positivity)) hW.2.2
        (norm_nonneg _) (by positivity)
    _=C/‖k‖*Real.exp (|k.im| * (|X|+|Y|)) := by
      rw [hsn]
      have hre : s.re=k.im := by simp [s,Complex.mul_re]
      rw [hre]
      calc
        _=C/‖k‖*(Real.exp (|k.im| * |min X Y|)*Real.exp (|k.im| * |max X Y|)) := by dsimp [C];ring
        _=_ := by rw [←Real.exp_add,←mul_add,absolute_min_max_sum]
    _≤C/goodRadius n*Real.exp (|k.im| * (|X|+|Y|)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le (good_radius_positive n) hkn) (Real.exp_pos _).le

end RWZ.SpectralContourCompletion
