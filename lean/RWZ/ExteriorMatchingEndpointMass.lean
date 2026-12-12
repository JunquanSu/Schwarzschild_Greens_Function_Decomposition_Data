import RWZ.ExteriorMatchingEndpointErrors

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Actual truncated descent mass above the first critical lift. The
MAIN tail theorem is translated without resetting the radial inverse. -/
theorem critical_descent_mass (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ (h δ B : ℝ) (s : ℂ),
      0 < h → h ≤ b → 0 < δ → Real.pi+δ ≤ B →
      (∫ t in (0:ℝ)..(B-Real.pi-δ), ‖ExteriorCollar.descentWeight .axial ell h B 1 s t‖) ≤ K/(‖s‖*δ) := by
  obtain ⟨b,K,hb,hK,hbound⟩ := exterior_critical_tail_actual_integral ell hell
  refine ⟨b,K,hb,hK,?_⟩
  intro h δ B s hh hhb hδ hB
  obtain ⟨hi,hk⟩ := hbound h δ hh hhb hδ
  have hδB : δ ≤ B-Real.pi := by linarith
  have he (t : ℝ) : exteriorVerticalDensity .axial ell h 1 (B-t) =
      exteriorCriticalTailDensity ell h ((B-Real.pi)-t) := by
    rw [ExteriorJost.critical_density_eq_vertical]
    congr 1
    ring
  have hpart : (∫ u in δ..(B-Real.pi), exteriorCriticalTailDensity ell h u) ≤ K/δ := by
    rw [intervalIntegral.integral_of_le hδB]
    exact (setIntegral_mono_set hi (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun _ hu => hu.1))).trans hk
  calc
    _ = (∫ t in (0:ℝ)..(B-Real.pi-δ), exteriorCriticalTailDensity ell h ((B-Real.pi)-t))/‖s‖ := by
      simp only [ExteriorCollar.descent_weight_norm _ _ _ _ (Or.inl rfl) s,he]
      rw [intervalIntegral.integral_div]
    _ = (∫ u in δ..(B-Real.pi), exteriorCriticalTailDensity ell h u)/‖s‖ := by
      rw [intervalIntegral.integral_comp_sub_left]
      congr 2 <;> ring
    _ ≤ (K/δ)/‖s‖ := div_le_div_of_nonneg_right hpart (norm_nonneg s)
    _ = _ := by ring

end RWZ.ExteriorMatchingEndpoint
