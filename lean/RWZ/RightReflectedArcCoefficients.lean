import RWZ.RightReflectedArcIdentity

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

/-- Both constants are constructed from actual real and vertical masses at
the chosen positive anchor. No desired coefficient estimate is an input. -/
theorem right_reflected_arc_coefficient_bounds (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ j : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius j →
      0 ≤ s.re → max 1 (2*potentialMass (physicalPotential p ell)) ≤ goodRadius j →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ (damping s σ).re →
        ‖RightJost.connectionA p ell hell σ s-1‖ ≤ L/goodRadius j ∧
        ‖RightJost.connectionB p ell hell σ s‖ ≤ C*Real.exp (2*s.re*a) := by
  let Q := potentialMass (physicalPotential p ell)
  have hQ : 0 ≤ Q := integral_nonneg fun t => abs_nonneg _
  obtain ⟨B,K,hB,hK,hrows⟩ := right_reflected_arc_vertical_rows p ell hell a ha
  let L := (2*Q*(B+K)+2*K+4*Q*B+K)/2
  let C := (B*(1+4*Q)+(B+K)*(1+2*Q))/2
  refine ⟨L,C,by dsimp [L]; positivity,by dsimp [C]; positivity,?_⟩
  intro j s hs hre hlarge σ hσ hd
  have hR : 0 < goodRadius j := good_radius_positive j
  have hs0 := horizon_arc_circle_nonzero j s hs
  have hR1 : 1 ≤ goodRadius j := (le_max_left _ _).trans hlarge
  have hRQ : 2*Q ≤ ‖s‖ := by rw [hs]; exact (le_max_right _ _).trans hlarge
  have hh := right_reflected_arc_horizon_rows p ell hell s hs0 hre hRQ a
  rw [hs] at hh
  have hu := hrows j s hs σ hσ hd
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  have hdw := hrows j (-s) (by simpa only [norm_neg] using hs) (-σ) (RightJost.opposite_direction hσ) hdm
  have hfn : ‖rightReflectedArcH0 p ell hell s a‖ ≤ 1+2*Q := by
    apply (right_reflected_arc_unit_norm _).trans
    have hq : 2*Q/goodRadius j ≤ 2*Q := (div_le_iff₀ hR).mpr
      (le_mul_of_one_le_right (by positivity) hR1)
    linarith [hh.1]
  have hgn : ‖rightReflectedArcH1 p ell hell s a‖ ≤ 1+4*Q := by
    apply (right_reflected_arc_unit_norm _).trans
    have hq : 4*Q/goodRadius j ≤ 4*Q := (div_le_iff₀ hR).mpr
      (le_mul_of_one_le_right (by positivity) hR1)
    linarith [hh.2]
  constructor
  · rw [right_reflected_arc_A_identity p ell hell a ha σ hσ s hs0 hd]
    have hp := right_reflected_arc_unit_product_error
      (rightReflectedArcH0 p ell hell s a) (rightReflectedArcV1 p ell σ s a)
      (goodRadius j) (2*Q) (2*K) (B+K) hR (by positivity) hh.1 hu.2.2.1 (hu.2.2.2 hR1)
    have hq := right_reflected_arc_unit_product_error
      (rightReflectedArcH1 p ell hell s a) (rightDirectArcEnvelope p ell σ s a)
      (goodRadius j) (4*Q) K B hR (by positivity) hh.2 hu.2.1 hu.1
    rw [show (rightReflectedArcH0 p ell hell s a*rightReflectedArcV1 p ell σ s a+
      rightReflectedArcH1 p ell hell s a*rightDirectArcEnvelope p ell σ s a)/2-1 =
      ((rightReflectedArcH0 p ell hell s a*rightReflectedArcV1 p ell σ s a-1)+
      (rightReflectedArcH1 p ell hell s a*rightDirectArcEnvelope p ell σ s a-1))/2 by ring,
      norm_div]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ (((2*Q)*(B+K)+2*K)/goodRadius j+((4*Q)*B+K)/goodRadius j)/2 :=
        div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hq)) (by norm_num)
      _ = L/goodRadius j := by dsimp [L]; ring
  · rw [right_reflected_arc_B_identity p ell hell a ha σ hσ s hs0 hd,norm_mul,norm_mul]
    norm_num only [norm_neg,norm_div,norm_one,Complex.norm_ofNat]
    have he : ‖Complex.exp (2*s*(a:ℂ))‖ = Real.exp (2*s.re*a) := by simp [Complex.norm_exp,Complex.mul_re]
    rw [he]
    have hn : ‖rightDirectArcEnvelope p ell (-σ) (-s) a*rightReflectedArcH1 p ell hell s a-
      rightReflectedArcV1 p ell (-σ) (-s) a*rightReflectedArcH0 p ell hell s a‖ ≤
        B*(1+4*Q)+(B+K)*(1+2*Q) := by
      apply (norm_sub_le _ _).trans
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hdw.1 hgn (norm_nonneg _) hB.le)
        (mul_le_mul (hdw.2.2.2 hR1) hfn (norm_nonneg _) (by positivity))
    calc
      _ ≤ ((1/2:ℝ)*Real.exp (2*s.re*a))*(B*(1+4*Q)+(B+K)*(1+2*Q)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = C*Real.exp (2*s.re*a) := by dsimp [C]; ring

theorem right_reflected_arc_A_lower {A : ℂ} {L R : ℝ} (hR : 0 < R)
    (hL : 2*L ≤ R) (he : ‖A-1‖ ≤ L/R) : (1/2:ℝ) ≤ ‖A‖ ∧ A ≠ 0 := by
  have hc : L/R ≤ (1/2:ℝ) := (div_le_iff₀ hR).mpr (by linarith)
  have hn := norm_sub_norm_le (1:ℂ) A
  rw [norm_sub_rev] at hn
  norm_num only [norm_one] at hn
  have hb : (1/2:ℝ) ≤ ‖A‖ := by linarith
  exact ⟨hb,norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hb)⟩

/-- High-radius actual A lower bound and actual reflected ratio estimate,
including the nonzero closed-frequency endpoints supplied by Locke's bridge. -/
theorem right_reflected_arc_ratio_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 ≤ C ∧ ∀ j : ℕ, R0 ≤ goodRadius j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → 0 ≤ s.re → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      0 ≤ (damping s σ).re → (1/2:ℝ) ≤ ‖RightJost.connectionA p ell hell σ s‖ ∧
        RightJost.connectionA p ell hell σ s ≠ 0 ∧
        ‖RightJost.connectionB p ell hell σ s/RightJost.connectionA p ell hell σ s‖ ≤
          C*Real.exp (2*s.re*a) := by
  obtain ⟨L,C,hL,hC,hb⟩ := right_reflected_arc_coefficient_bounds p ell hell a ha
  let R0 := max 1 (max (2*potentialMass (physicalPotential p ell)) (2*L))
  refine ⟨R0,2*C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),by positivity,?_⟩
  intro j hR s hs hre σ hσ hd
  have hbase : max 1 (2*potentialMass (physicalPotential p ell)) ≤ goodRadius j := by
    apply max_le ((le_max_left _ _).trans hR)
    exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans hR
  have hc := hb j s hs hre hbase σ hσ hd
  have hlow := right_reflected_arc_A_lower (good_radius_positive j)
    ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hR) hc.1
  refine ⟨hlow.1,hlow.2,?_⟩
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hlow.2)).mpr
  have hm := mul_le_mul_of_nonneg_left hlow.1 (show 0 ≤ 2*C*Real.exp (2*s.re*a) by positivity)
  nlinarith [hc.2]

end RWZ
