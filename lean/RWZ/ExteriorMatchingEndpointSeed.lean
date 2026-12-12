import RWZ.ExteriorMatchingEndpointErrors

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex

/-- The actual far endpoint seed is DERIVED on the whole frequency
disk, for BOTH normalized rows. No physical matching seed is assumed. -/
theorem actual_far_seed (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a R B : ℝ) (s : ℂ),
      0 < a → 8*(a+1) ≤ R → ExteriorCollar.farHeight < B → ‖s+(R:ℂ)‖ ≤ a →
      ‖(farUnitState ell (1/R) B (ExteriorCollar.collarTilt a R) s).1-1‖ ≤ C/R ∧
      ‖(farUnitState ell (1/R) B (ExteriorCollar.collarTilt a R) s).2-1‖ ≤ C/R := by
  obtain ⟨C,hC,hbound⟩ := ExteriorCollar.physical_mirror_mass_bound .axial ell hell
  refine ⟨4*Real.exp C*C,by positivity,?_⟩
  intro a R B s ha hR hB hs
  obtain ⟨hR0,_,_,hh,hh1⟩ := ExteriorCollar.collar_tilt_control ha hR
  have haray := ExteriorCollar.collar_disk_admissible ha hR hB.le (Or.inl rfl)
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  let W := ExteriorCollar.mirrorPotential .axial ell (1/R) B (ExteriorCollar.collarTilt a R) 1
  let z := ExteriorCollar.damping s (ExteriorCollar.collarTilt a R) 1
  let m := ExteriorJost.mass W/‖z‖
  have hd : 0 ≤ z.re := le_trans (by norm_num : (0:ℝ) ≤ 1)
    (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hs)
  have hz := ExteriorCollar.damping_ne_zero (eta := ExteriorCollar.collarTilt a R) hs0 (Or.inl rfl)
  have hi := ExteriorCollar.mirror_potential_integrable .axial ell hell haray
  have hc := ExteriorCollar.mirror_potential_continuous .axial ell hell haray
  have hm : m ≤ C/(‖s‖*B) := by
    apply (div_le_div_of_nonneg_left (ExteriorJost.mass_nonneg W) (norm_pos_iff.mpr hs0)
      (ExteriorCollar.damping_norm_lower (Or.inl rfl))).trans
    exact (div_le_div_of_nonneg_right (hbound _ _ _ _ haray) (norm_nonneg s)).trans_eq (by ring)
  have hmC : m ≤ C := hm.trans (ExteriorCollar.collar_disk_mass_ratio ha hR hs hB hC.le).1
  have hnorm : (R/2:ℝ) ≤ ‖s‖ := by
    have hp := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.2.2.2
    rw [mul_one_div] at hp
    have hp' := (le_div_iff₀ hR0).mp hp
    linarith
  have hB1 : 1 ≤ B := by linarith [ExteriorCollar.far_height_large]
  have hprod : R/2 ≤ ‖s‖*B := hnorm.trans
    (le_mul_of_one_le_right (norm_nonneg s) hB1)
  have hmR : m ≤ 2*C/R := hm.trans ((div_le_div_of_nonneg_left hC.le
    (by positivity : 0 < R/2) hprod).trans_eq (by ring))
  have he := ordered_unit_errors hd hz hi hc 0
  rw [far_unit_state_formula ell (1/R) B (ExteriorCollar.collarTilt a R) hs0]
  simp only [ExteriorCollar.farEnvelope,ExteriorCollar.farFlux,neg_zero]
  have hb : 2*Real.exp m*m ≤ (4*Real.exp C*C)/R := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmC) (by norm_num)) hmR
      (div_nonneg (ExteriorJost.mass_nonneg W) (norm_nonneg z))
      (by positivity : 0 ≤ 2*Real.exp C)).trans_eq (by ring)
  have hm0 : 0 ≤ m := div_nonneg (ExteriorJost.mass_nonneg W) (norm_nonneg z)
  constructor
  · apply he.1.trans (le_trans ?_ hb)
    nlinarith [Real.exp_pos m]
  · exact he.2.trans hb

end RWZ.ExteriorMatchingEndpoint
