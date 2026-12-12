import RWZ.SpectralContourRefinementRegion

namespace RWZ.SpectralContourRefinement
open Set Complex Finset ActualFiniteSpectralContour
open scoped BigOperators

theorem known_center_in_closed_box : (2+I:ℂ)∈cellRect 1 1 3 0 2 := by
  rw [cell_signed_coordinates (Or.inl rfl) (by norm_num : (1:ℝ)≤3) (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem known_other_center_outside : (8+I:ℂ)∉cellRect 1 1 3 0 2 := by
  rw [cell_signed_coordinates (Or.inl rfl) (by norm_num : (1:ℝ)≤3) (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem known_actual_region_geometry_nonvacuity (c M η : ℝ) (hc : 0<c) (hη : 0<η) :
    ∃ (P : ContourPlan 2 (by norm_num) c) (_Q : Refinement P η),M<P.R ∧ P.ε<η :=
  actual_refinement_exists 2 (by norm_num) c hc M η hη

end RWZ.SpectralContourRefinement
