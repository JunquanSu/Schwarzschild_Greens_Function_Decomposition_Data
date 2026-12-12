import RWZ.SpectralContourCompletionAxisCommon
import RWZ.SpectralContourRefinementOriginPhysical

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

noncomputable def actualASSpectralTerm (p : Parity) (ell : ℕ) (T X Y : ℝ) : ℂ :=
  Complex.exp (-(darbouxGamma (multipoleL ell):ℂ)*(T:ℂ))*asResidueS p ell X Y

theorem actual_AS_weighted_source_dictionary (p : Parity) (ell : ℕ) (T X Y : ℝ) :
    -I*actualASWeightedCoefficient p ell T X Y=actualASSpectralTerm p ell T X Y := by
  simp only [actualASWeightedCoefficient,actualASSpectralTerm,←mul_assoc]
  norm_num

/-- All axial candidates have now been restored and evaluated EXACTLY,
including the genuine common AS pole. ONE actual origin-grid block and
ONE actual full cut remain, on the SAME connected finite contour. -/
theorem actual_full_finite_residue_assembly {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (hc : 0<c) (P : ContourPlan ell hell c)
    (hg : P.ε∉PhysicalContourRadii.badLevels ell hell) (p : Parity) (T X Y : ℝ) :
    ∃ (η : ℝ) (Q : Refinement P η) (G : OriginGridBlock Q),0<η ∧ η≤P.ε ∧
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
        outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
        (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+
        (2*Real.pi:ℂ)*I*actualASWeightedCoefficient p ell T X Y-
        (2*Real.pi:ℂ)*(∫v in -yFine P Q.n G.bottom..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0 := by
  obtain ⟨η,Q,hη,hηeps,haxis⟩ := actual_axis_common_refinement P hg p T X Y
  obtain ⟨G⟩ := actual_origin_grid_block Q
  have he : LowerOriginEndpoint P Q.n G.bottom := ⟨G.bottom_le,actual_origin_bottom_next G⟩
  have h := actual_complete_cut_finite_identity hc Q p T X Y (by have := G.top_le;have := G.height_pos;omega) he
  refine ⟨η,Q,G,hη,hηeps,?_⟩
  linear_combination h-haxis

end RWZ.SpectralContourCompletion
