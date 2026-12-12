import RWZ.SpectralContourRefinementOriginPhysical

namespace RWZ.SpectralContourRefinement
open Set Complex Finset ActualFiniteSpectralContour
open scoped BigOperators

theorem known_open_endpoint_omitted : ¬(∃ y∈Set.Icc (1:ℝ) 2,|y|<1) := by
  rw [real_interval_meets_open (by norm_num : (1:ℝ)≤2) (by norm_num : (0:ℝ)<1)]
  norm_num

theorem known_origin_top_row_zero : stepMark 2 4 4=0 := by norm_num [stepMark]

theorem known_individual_left_shell_nonzero :
    hEdge (fun _ : ℂ => (1:ℂ)) (-1) 0 1 (-1)-hEdge (fun _ : ℂ => (1:ℂ)) (-1) 0 1 1+
      (-I)*vEdge (fun _ : ℂ => (1:ℂ)) (-1) 1 (-1) 1= -2*I := by
  norm_num [hEdge,vEdge,intervalIntegral.integral_const]
  ring

end RWZ.SpectralContourRefinement
