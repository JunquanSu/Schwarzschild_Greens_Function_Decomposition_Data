import RWZ.ExteriorCriticalTail
import RWZ.ExteriorJostBoundaryApproach

namespace RWZ.ExteriorJost
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem upper_tail_translate (f : ℝ → ℝ) (a b : ℝ) :
    (∫ u in Ioi b, f (a+u)) = ∫ y in Ioi (a+b), f y := by
  rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi]
  have he : (Ioi b).indicator (fun u => f (a+u)) =
      fun u => (Ioi (a+b)).indicator f (u+a) := by
    funext u
    by_cases h : b < u
    · rw [indicator_of_mem (show u ∈ Ioi b from h),
        indicator_of_mem (show u+a ∈ Ioi (a+b) by change a+b<u+a; linarith)]
      congr 1
      ring
    · rw [indicator_of_not_mem (show u ∉ Ioi b from h),
        indicator_of_not_mem (show u+a ∉ Ioi (a+b) by change ¬a+b<u+a; linarith)]
  rw [he]
  exact integral_add_right_eq_self _ a

theorem critical_density_eq_vertical (ell : ℕ) (h u : ℝ) :
    exteriorCriticalTailDensity ell h u = exteriorVerticalDensity .axial ell h 1 (Real.pi+u) := by
  unfold exteriorCriticalTailDensity exteriorVerticalDensity exteriorCriticalTailPoint exteriorRayPoint
  simp only [zero_mul,mul_one,one_mul,zero_add,add_zero]
  congr 2
  ring

/-- Actual one-sided mass at the physical upper matching endpoint. -/
theorem critical_tail_past_mass (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ h δ : ℝ, 0 < h → h ≤ b → 0 < δ →
      pastMass (rayPotential .axial ell h 1) (-(Real.pi+δ)) ≤ K/δ := by
  obtain ⟨b,K,hb,hK,hbound⟩ := exterior_critical_tail_actual_integral ell hell
  refine ⟨b,K,hb,hK,?_⟩
  intro h δ hh hhb hδ
  have ht := (hbound h δ hh hhb hδ).2
  rw [ray_past_mass,neg_neg]
  have he : (∫ u in Ioi δ, exteriorCriticalTailDensity ell h u) =
      ∫ y in Ioi (Real.pi+δ), exteriorVerticalDensity .axial ell h 1 y := by
    simp only [critical_density_eq_vertical]
    exact upper_tail_translate _ _ _
  rwa [←he]

theorem point_mass_mono {W : ℝ → ℂ} (hW : Integrable W) {u X : ℝ} (hu : u ≤ X) :
    pastMass W u ≤ pastMass W X := by
  simp only [pastMass,GreenKernel.Volt.partialMass,abs_of_nonneg (norm_nonneg _)]
  apply setIntegral_mono_set hW.norm.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
  exact Eventually.of_forall (fun _ hz => le_trans hz hu)

end RWZ.ExteriorJost
