import RWZ.JostCircleBoundsUPCollar

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

theorem jost_circle_bounds_UP_transport (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : s ≠ 0) (σ : ℝ) (A X : ℝ) :
    ‖jostCircleUPState p ell σ s X‖ ≤ sqrt 2*‖jostCircleUPState p ell σ s A‖*
      Real.exp (|s.re| * |X-A|+potentialMass (physicalPotential p ell)/(2*‖s‖)) := by
  apply horizon_state_transport_norm_of_energy
  have he := horizon_state_transport_energy_growth (physical_potential_properties p ell hell).1
    (physical_potential_properties p ell hell).2.1 hs
    (fun t => ContinuedUP.value_hasDerivAt p ell hell σ s t)
    (fun t => ContinuedUP.first_hasDerivAt p ell hell σ s t) A X
  convert he using 1
  congr 2
  field_simp
  <;> ring

theorem jost_circle_bounds_right_geometry (s : ℂ) (hR : 1 ≤ ‖s‖) (Q : ℝ) (hQ : 0 ≤ Q) (X : ℝ) :
    |s.re| * |X-1/‖s‖|+Q/(2*‖s‖) ≤ |s.re| * |X|+1+Q/2 := by
  have hn : 0 < ‖s‖ := by linarith
  have hdist : |X-1/‖s‖| ≤ |X|+1/‖s‖ := by
    simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (one_div_nonneg.mpr hn.le)] using abs_sub_le X 0 (1/‖s‖)
  have hm := mul_le_mul_of_nonneg_left hdist (abs_nonneg s.re)
  have hc : |s.re|/‖s‖ ≤ 1 := (div_le_one hn).mpr (Complex.abs_re_le_norm s)
  have hq : Q/(2*‖s‖) ≤ Q/2 := (div_le_iff₀ (by positivity)).mpr
    (by have hh := mul_le_mul_of_nonneg_left hR hQ; nlinarith)
  have hid : |s.re| * (1/‖s‖) = |s.re|/‖s‖ := by ring
  nlinarith

noncomputable def jostCircleUPConstant (K Q : ℝ) : ℝ :=
  sqrt 2*jostCircleUPCollarConstant K*Real.exp (1+Q/2)

/-- Actual continued UP, all finite X, BOTH admissible banks, every complex
frequency of norm>=1. No inverse-incidence or W lower bound is used. -/
theorem jost_circle_bounds_UP_physical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ ‖s‖ → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ (damping s σ).re → ∀ X : ℝ,
      ‖jostCircleUPState p ell σ s X‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨K,hK,hb⟩ := jost_circle_bounds_UP_collar p ell hell
  let Q := potentialMass (physicalPotential p ell)
  have hQ : 0 ≤ Q := integral_nonneg fun t => abs_nonneg _
  refine ⟨jostCircleUPConstant K Q,?_,?_⟩
  · unfold jostCircleUPConstant
    exact mul_pos (mul_pos (sqrt_pos.2 (by norm_num)) (jost_circle_bounds_UP_collar_constant_positive hK)) (Real.exp_pos _)
  · intro s hR σ hσ hd X
    have hs : s ≠ 0 := norm_pos_iff.mp (by linarith)
    have ht := jost_circle_bounds_UP_transport p ell hell s hs σ (1/‖s‖) X
    have hg := jost_circle_bounds_right_geometry s hR Q hQ X
    apply ht.trans
    calc
      _ ≤ (sqrt 2*jostCircleUPCollarConstant K)*Real.exp (|s.re| * |X|+1+Q/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hb s hR σ hσ hd) (sqrt_nonneg _))
          (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
          (mul_nonneg (sqrt_nonneg _) (jost_circle_bounds_UP_collar_constant_positive hK).le)
      _ = _ := by
        unfold jostCircleUPConstant
        rw [show |s.re| * |X|+1+Q/2 = |s.re| * |X|+(1+Q/2) by ring,Real.exp_add]
        ring

theorem jost_circle_bounds_UP (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ (damping s σ).re → ∀ X : ℝ,
      ‖jostCircleUPState p ell σ s X‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨C,hC,hb⟩ := jost_circle_bounds_UP_physical p ell hell
  obtain ⟨J0,hJ⟩ := Filter.eventually_atTop.mp (good_radius_atTop.eventually_ge_atTop (1:ℝ))
  exact ⟨C,hC,J0,fun j hj s hs σ hσ hd X => hb s (by rw [hs]; exact hJ j hj) σ hσ hd X⟩

theorem jost_circle_bounds_UP_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ (damping s σ).re → ∀ X : ℝ,
      ‖ContinuedUP.value p ell σ s X‖ ≤ C*Real.exp (|s.re| * |X|) ∧
      ‖deriv (ContinuedUP.value p ell σ s) X/s‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨C,hC,J0,hb⟩ := jost_circle_bounds_UP p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro j hj s hs σ hσ hd X
  have ht := hb j hj s hs σ hσ hd X
  rw [ContinuedUP.value_derivative p ell hell σ s]
  exact ⟨(norm_fst_le (jostCircleUPState p ell σ s X)).trans ht,
    (norm_snd_le (jostCircleUPState p ell σ s X)).trans ht⟩

end RWZ
