import RWZ.SpectralContourCompletionLeftDensity
import RWZ.SpectralContourCompletionLeftFinite

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval

theorem actual_left_lower_outer_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) :
    leftOuterLower (leftDirectIntegrand p ell hell T X Y) (goodRadius m)=
      ∫θ in (0:ℝ)..Real.pi,horizonArcDirectDensity p ell hell m T X Y θ := by
  rw [←(actual_left_circle_rectangle p ell hell T X Y m).1]
  unfold semicircleIntegral
  simp_rw [actual_left_lower_circle_density]

theorem actual_left_upper_outer_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) (hQ : potentialMass (physicalPotential p ell)<goodRadius m) :
    leftOuterUpper (leftReflectedGerm p ell hell T X Y) (goodRadius m)=
      ∫θ in (0:ℝ)..Real.pi,horizonLeftReflectedDensity (horizonArcExpansion p ell hell) m T X Y θ := by
  rw [←(actual_left_circle_rectangle p ell hell T X Y m).2]
  unfold semicircleIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  change ∀ᵐθ : ℝ ∂volume.restrict (uIoc 0 Real.pi),_
  rw [ae_restrict_iff' measurableSet_uIoc]
  have he : ∀ᵐθ : ℝ ∂volume,θ≠Real.pi := by rw [ae_iff];simp
  filter_upwards [he] with θ hθ
  intro ht
  rw [uIoc_of_le Real.pi_pos.le] at ht
  exact actual_left_upper_circle_density p ell hell T X Y m hQ ⟨ht.1,lt_of_le_of_ne ht.2 hθ⟩

/-- Both actual LEFT rectangular outers vanish in the strict mixed
window. Old circle theorems are consumed through exact actual component
and dk dictionaries; no desired outer limit or new physical estimate is
assumed. The old mass requirement is automatically eventual. -/
theorem actual_left_mixed_outer_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : X<0) (hY : Y<0) (hd : |X-Y|<T) (hB : T < -(X+Y)) :
    Tendsto (fun m : ℕ=>leftMixedOuter p ell hell T X Y (goodRadius m)) atTop (𝓝 0) := by
  have hD : Tendsto (fun m : ℕ=>leftOuterLower (leftDirectIntegrand p ell hell T X Y) (goodRadius m)) atTop (𝓝 0) :=
    (horizon_arc_direct_lower_vanishes p ell hell T X Y hX hY hd).congr'
      (Eventually.of_forall (fun m=>(actual_left_lower_outer_dictionary p ell hell T X Y m).symm))
  have hF : Tendsto (fun m : ℕ=>leftOuterUpper (leftReflectedGerm p ell hell T X Y) (goodRadius m)) atTop (𝓝 0) := by
    apply (horizon_arc_reflected_upper_vanishes p ell hell T X Y hB).congr'
    filter_upwards [good_radius_atTop.eventually_gt_atTop (potentialMass (physicalPotential p ell))] with m hm
    exact (actual_left_upper_outer_dictionary p ell hell T X Y m hm).symm
  simpa only [leftMixedOuter,add_zero] using hF.add hD

end RWZ.SpectralContourCompletion
