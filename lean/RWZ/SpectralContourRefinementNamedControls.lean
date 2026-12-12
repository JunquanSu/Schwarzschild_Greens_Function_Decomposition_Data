import RWZ.SpectralContourRefinementNamed

namespace RWZ.SpectralContourRefinement
open Set Complex Finset ActualFiniteSpectralContour
open scoped BigOperators

theorem known_actual_named_nonvacuity (c M η : ℝ) (hc : 0<c) (hη : 0<η) :
    ∃ (P : ContourPlan 2 (by norm_num) c) (_Q : Refinement P η),M<P.R ∧ P.ε<η :=
  actual_refinement_exists 2 (by norm_num) c hc M η hη

theorem known_grid_vertex_keeps_two :
    stepMark 1 3 1=1 ∧ stepMark 1 3 2=1 ∧ stepMark 1 3 0=0 ∧ stepMark 1 3 3=0 := by
  norm_num [stepMark]

theorem known_common_signed_loss : ((0:ℂ)-1)= -1 := by norm_num

theorem known_component_nonzero :
    -exclusionBoundary (fun _ _ => (0:ℂ))
      (fun i j => if i=3 ∧ j=2 then (1:ℂ) else 0)
      (fun i j => stepMark 2 3 i*stepMark 2 3 j) I 4 4=I := by
  norm_num [exclusionBoundary,stepMark,Finset.sum_range_succ]

end RWZ.SpectralContourRefinement
