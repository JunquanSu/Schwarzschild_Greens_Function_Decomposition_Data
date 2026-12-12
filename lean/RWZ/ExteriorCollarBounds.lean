import RWZ.ExteriorCollarJost

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Actual normalized BOTH-row estimate. This uses the constructed
ordered series and actual physical tail, with no incidence premise. -/
theorem far_state_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h B eta sig : ℝ) (s : ℂ) (t : ℝ),
      RayAdmissible h B eta sig → s ≠ 0 → 0 ≤ (damping s eta sig).re →
      ‖farJost p ell h B eta sig s t/Complex.exp (-s*point h B eta sig t)‖ ≤
        Real.exp (C/(‖s‖*B)) ∧
      ‖farPrime p ell h B eta sig s t/(-s*Complex.exp (-s*point h B eta sig t))‖ ≤
        Real.exp (C/(‖s‖*B))*(1+C/(‖s‖*B)) := by
  obtain ⟨C,hC,hb⟩ := physical_mirror_mass_bound p ell hell
  refine ⟨C,hC,?_⟩
  intro h B eta sig s t ha hs hd
  have hz := damping_ne_zero (eta := eta) hs ha.2.2.2
  have hi := mirror_potential_integrable p ell hell ha
  have hc := mirror_potential_continuous p ell hell ha
  have hB : 0 < B := by linarith [admissible_height ha]
  have hM : ExteriorJost.mass (mirrorPotential p ell h B eta sig)/‖damping s eta sig‖ ≤ C/(‖s‖*B) := by
    apply (div_le_div_of_nonneg_left (ExteriorJost.mass_nonneg _) (norm_pos_iff.mpr hs)
      (damping_norm_lower ha.2.2.2)).trans
    apply (div_le_div_of_nonneg_right (hb h B eta sig ha) (norm_nonneg s)).trans_eq
    ring
  have hE := Real.exp_le_exp.mpr hM
  constructor
  · rw [far_value_formula]
    simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    exact (ExteriorJost.envelope_uniform_bound hd hz hi hc (-t)).trans hE
  · rw [far_prime_formula p ell h B eta sig t s hs ha.2.2.2]
    simp only [mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))]
    exact (ExteriorJost.normalized_second_bound hd hz hi hc (-t)).trans
      (mul_le_mul hE (add_le_add_left hM 1)
        (by have := ExteriorJost.mass_nonneg (mirrorPotential p ell h B eta sig); positivity)
        (Real.exp_pos _).le)

end RWZ.ExteriorCollar
