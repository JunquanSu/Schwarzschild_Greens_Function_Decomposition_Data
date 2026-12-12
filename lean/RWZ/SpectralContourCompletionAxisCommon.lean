import RWZ.SpectralContourCompletionAxisValue

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement SpectralAxisBlock
open scoped Topology Interval BigOperators

private theorem positive_finite_window (F : Finset ℂ) (r : ℂ→ℝ)
    (hr : ∀k∈F,0<r k) : ∃d : ℝ,0<d ∧ ∀k∈F,d≤r k := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨d,hd,hF⟩ := ih (fun k hk => hr k (mem_insert_of_mem hk))
    refine ⟨min d (r a),lt_min hd (hr a (mem_insert_self a F)),?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hF k hk)

/-- ONE automatically chosen actual refinement fits EVERY derived
physical axial window and is smaller than epsilon. The actual finite
axis-cycle minus all restored gaps is exactly the retained AS term. -/
theorem actual_axis_common_refinement {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (hg : P.ε∉PhysicalContourRadii.badLevels ell hell)
    (p : Parity) (T X Y : ℝ) :
    ∃ (η : ℝ) (Q : Refinement P η),0<η ∧ η≤P.ε ∧
      retainedAxisCycles P Q.n p T X Y-I*(∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)=
        (2*Real.pi:ℂ)*I*actualASWeightedCoefficient p ell T X Y := by
  classical
  let r : ℂ→ℝ := fun k => if hk : k∈retainedAxisPoints P then
    (actual_named_axis_point_value P p T X Y hk).choose else 1
  have hrs (k : ℂ) (hk : k∈retainedAxisPoints P) : 0<r k ∧
      ∀ {η : ℝ} (Q : Refinement P η),Q.h<r k →
        namedPoleCycle P Q.n k p T X Y=
          (2*Real.pi:ℂ)*I*(if k=cutPoint (darbouxGamma (multipoleL ell)) then
            actualASWeightedCoefficient p ell T X Y else 0)+I*actualAxisGapCut Q p T X Y k := by
    simpa only [r,dif_pos hk] using (actual_named_axis_point_value P p T X Y hk).choose_spec
  obtain ⟨d,hd,hdr⟩ := positive_finite_window (retainedAxisPoints P) r (fun k hk => (hrs k hk).1)
  let η := min P.ε d
  have hη : 0<η := lt_min P.ε_pos hd
  obtain ⟨Q⟩ := actual_refinement_for_plan P hg hη
  have hEq (k : ℂ) (hk : k∈retainedAxisPoints P) :
      namedPoleCycle P Q.n k p T X Y=
        (2*Real.pi:ℂ)*I*(if k=cutPoint (darbouxGamma (multipoleL ell)) then
          actualASWeightedCoefficient p ell T X Y else 0)+I*actualAxisGapCut Q p T X Y k :=
    (hrs k hk).2 Q ((Q.h_lt.trans_le (min_le_right _ _)).trans_le (hdr k hk))
  have hmem : cutPoint (darbouxGamma (multipoleL ell))∈retainedAxisPoints P := by
    simpa only [cutPoint] using actual_AS_in_retained_axis P
  have hcoef : (∑k∈retainedAxisPoints P,if k=cutPoint (darbouxGamma (multipoleL ell)) then
      actualASWeightedCoefficient p ell T X Y else 0)=actualASWeightedCoefficient p ell T X Y := by
    simp [hmem]
  have hsum := Finset.sum_congr rfl hEq
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  rw [hcoef] at hsum
  refine ⟨η,Q,hη,min_le_left _ _,?_⟩
  change (∑k∈retainedAxisPoints P,namedPoleCycle P Q.n k p T X Y)-_= _
  linear_combination hsum

end RWZ.SpectralContourCompletion
