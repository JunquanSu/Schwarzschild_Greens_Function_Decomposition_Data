import RWZ.SpectralContourRefinementRightMixedUniformEnvelope

namespace RWZ.SpectralContourRefinement.RightMixed
open Real Complex Set Filter MeasureTheory ExteriorJost
open scoped Topology

/-- Actual B/A source estimates on ALL large closed-UHP frequencies,
obtained from the same physical rows with norm threshold, not a circle-only
bound transplanted to a rectangle. -/
theorem actual_coefficient_uniform (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ s : ℂ,max 1 (2*potentialMass (physicalPotential p ell)) ≤ ‖s‖ →
      0 ≤ s.re →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ (damping s σ).re →
        ‖RightJost.connectionA p ell hell σ s-1‖ ≤ L/‖s‖ ∧
        ‖RightJost.connectionB p ell hell σ s‖ ≤ C*Real.exp (2*s.re*a) := by
  let Q := potentialMass (physicalPotential p ell)
  have hQ : 0 ≤ Q := integral_nonneg fun t => abs_nonneg _
  obtain ⟨B,K,hB,hK,hrows⟩ := actual_vertical_rows_uniform p ell hell a ha
  let L := (2*Q*(B+K)+2*K+4*Q*B+K)/2
  let C := (B*(1+4*Q)+(B+K)*(1+2*Q))/2
  refine ⟨L,C,by dsimp [L]; positivity,by dsimp [C]; positivity,?_⟩
  intro s hlarge hre σ hσ hd
  have hR : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlarge)
  have hs0 : s≠0 := norm_pos_iff.mp hR
  have hR1 : 1 ≤ ‖s‖ := (le_max_left _ _).trans hlarge
  have hRQ : 2*Q ≤ ‖s‖ := (le_max_right _ _).trans hlarge
  have hh := right_reflected_arc_horizon_rows p ell hell s hs0 hre hRQ a
  have hu := hrows s hR1 σ hσ hd
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  have hdw := hrows (-s) (by simpa only [norm_neg] using hR1) (-σ) (RightJost.opposite_direction hσ) hdm
  have hfn : ‖rightReflectedArcH0 p ell hell s a‖ ≤ 1+2*Q := by
    apply (right_reflected_arc_unit_norm _).trans
    have hq : 2*Q/‖s‖ ≤ 2*Q := (div_le_iff₀ hR).mpr
      (le_mul_of_one_le_right (by positivity) hR1)
    linarith [hh.1]
  have hgn : ‖rightReflectedArcH1 p ell hell s a‖ ≤ 1+4*Q := by
    apply (right_reflected_arc_unit_norm _).trans
    have hq : 4*Q/‖s‖ ≤ 4*Q := (div_le_iff₀ hR).mpr
      (le_mul_of_one_le_right (by positivity) hR1)
    linarith [hh.2]
  constructor
  · rw [right_reflected_arc_A_identity p ell hell a ha σ hσ s hs0 hd]
    have hp := right_reflected_arc_unit_product_error
      (rightReflectedArcH0 p ell hell s a) (rightReflectedArcV1 p ell σ s a)
      (‖s‖) (2*Q) (2*K) (B+K) hR (by positivity) hh.1 hu.2.2.1 hu.2.2.2
    have hq := right_reflected_arc_unit_product_error
      (rightReflectedArcH1 p ell hell s a) (rightDirectArcEnvelope p ell σ s a)
      (‖s‖) (4*Q) K B hR (by positivity) hh.2 hu.2.1 hu.1
    rw [show (rightReflectedArcH0 p ell hell s a*rightReflectedArcV1 p ell σ s a+
      rightReflectedArcH1 p ell hell s a*rightDirectArcEnvelope p ell σ s a)/2-1 =
      ((rightReflectedArcH0 p ell hell s a*rightReflectedArcV1 p ell σ s a-1)+
      (rightReflectedArcH1 p ell hell s a*rightDirectArcEnvelope p ell σ s a-1))/2 by ring,
      norm_div]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ (((2*Q)*(B+K)+2*K)/‖s‖+((4*Q)*B+K)/‖s‖)/2 :=
        div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hq)) (by norm_num)
      _ = L/‖s‖ := by dsimp [L]; ring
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
        (mul_le_mul hdw.2.2.2 hfn (norm_nonneg _) (by positivity))
    calc
      _ ≤ ((1/2:ℝ)*Real.exp (2*s.re*a))*(B*(1+4*Q)+(B+K)*(1+2*Q)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = C*Real.exp (2*s.re*a) := by dsimp [C]; ring

/-- Actual large-frequency A is bounded away from zero, uniformly over
closed compatible UHP banks. Threshold and reflection constant are outputs. -/
theorem actual_ratio_uniform (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (a : ℝ) (ha : 0<a) :
    ∃ R0 C : ℝ,1≤R0 ∧ 0≤C ∧ ∀ s : ℂ,R0≤‖s‖ → 0≤s.re →
      ∀ σ : ℝ,(σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        (1/2:ℝ)≤‖RightJost.connectionA p ell hell σ s‖ ∧
        RightJost.connectionA p ell hell σ s≠0 ∧
        ‖RightJost.connectionB p ell hell σ s/RightJost.connectionA p ell hell σ s‖≤C*Real.exp (2*s.re*a) := by
  obtain ⟨L,C,hL,hC,hb⟩ := actual_coefficient_uniform p ell hell a ha
  let R0:=max 1 (max (2*potentialMass (physicalPotential p ell)) (2*L))
  refine ⟨R0,2*C,le_max_left _ _,by positivity,?_⟩
  intro s hR hre σ hσ hd
  have hbase : max 1 (2*potentialMass (physicalPotential p ell))≤‖s‖ := by
    apply max_le ((le_max_left _ _).trans hR)
    exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans hR
  have hc := hb s hbase hre σ hσ hd
  have hn : 0<‖s‖ := zero_lt_one.trans_le (hbase.trans' (le_max_left _ _))
  have hlow := right_reflected_arc_A_lower hn
    ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hR) hc.1
  refine ⟨hlow.1,hlow.2,?_⟩
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hlow.2)).mpr
  have hm := mul_le_mul_of_nonneg_left hlow.1 (show 0≤2*C*Real.exp (2*s.re*a) by positivity)
  nlinarith [hc.2]

end RWZ.SpectralContourRefinement.RightMixed
