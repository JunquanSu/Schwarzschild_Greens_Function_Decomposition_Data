import RWZ.ExteriorCollarDescent
import RWZ.ExteriorCollarBounds

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

theorem descent_point_vertical (h B sig t : ℝ) :
    descentPoint h B sig t = exteriorRayPoint h 0 sig (B-t) := by
  unfold descentPoint base exteriorRayPoint ExteriorJost.speed
  push_cast
  ring

theorem descent_weight_norm (p : Parity) (ell : ℕ) (h B : ℝ) {sig : ℝ}
    (hsig : sig = 1 ∨ sig = -1) (s : ℂ) (t : ℝ) :
    ‖descentWeight p ell h B sig s t‖ = exteriorVerticalDensity p ell h sig (B-t)/‖s‖ := by
  rw [descentWeight,norm_div,norm_mul,ExteriorJost.speed_norm hsig,one_mul]
  rw [descentPotential,descent_point_vertical]
  rfl

/-- The finite vertical piece uses the proved physical C/h integral.
It is not replaced by a supremum near the critical points. -/
theorem descent_weight_integral_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h B sig : ℝ) (s : ℂ),
      0 < h → h ≤ 1 → 0 ≤ B → (sig = 1 ∨ sig = -1) →
      (∫ t in (0:ℝ)..B, ‖descentWeight p ell h B sig s t‖) ≤ C/(‖s‖*h) := by
  obtain ⟨C,hC,hb⟩ := exterior_physical_vertical_integral p ell hell
  refine ⟨C,hC,?_⟩
  intro h B sig s hh hh1 hB hsig
  obtain ⟨hi,hm⟩ := hb h sig hh hh1 hsig
  have hpart : (∫ t in (0:ℝ)..B, exteriorVerticalDensity p ell h sig t) ≤ C/h := by
    rw [intervalIntegral.integral_of_le hB]
    exact (setIntegral_mono_set hi (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun t ht => ht.1))).trans hm
  calc
    _ = (∫ t in (0:ℝ)..B, exteriorVerticalDensity p ell h sig (B-t))/‖s‖ := by
      simp only [descent_weight_norm p ell h B hsig s]
      rw [intervalIntegral.integral_div]
    _ = (∫ t in (0:ℝ)..B, exteriorVerticalDensity p ell h sig t)/‖s‖ := by
      rw [intervalIntegral.integral_comp_sub_left]
      simp only [sub_self,sub_zero]
    _ ≤ (C/h)/‖s‖ := div_le_div_of_nonneg_right hpart (norm_nonneg s)
    _ = _ := by ring

end RWZ.ExteriorCollar
