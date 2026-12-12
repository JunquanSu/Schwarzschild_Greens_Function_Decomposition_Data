import RWZ.SpectralContourRefinementResidueSum

namespace RWZ.SpectralContourRefinement
open Set Complex Finset ActualFiniteSpectralContour
open scoped BigOperators

theorem known_left_rectangle_endpoints : bankLeft (-1) 2 3= -3 ∧ bankRight (-1) 2 3= -2 := by
  norm_num [bankLeft,bankRight]

theorem known_actual_residue_assembly_nonvacuity (c M η : ℝ) (hc : 0<c) (hη : 0<η) :
    ∃ (P : ContourPlan 2 (by norm_num) c) (_Q : Refinement P η),M<P.R ∧ P.ε<η :=
  actual_refinement_exists 2 (by norm_num) c hc M η hη

theorem known_source_frequency_tangent : -(I:ℂ)*(-I)= -1 := by norm_num

end RWZ.SpectralContourRefinement
