import RWZ.SpectralOrdinaryNamedPhysical

namespace RWZ.SpectralOrdinaryNamed.Controls
open Complex SpectralContourRefinement SpectralContourCompletion

theorem correct_left_period :
    rectangularPeriod (fun z : ℂ=>(z-(-1-I))⁻¹) (-1) 0 2 (-2) 0=(2*Real.pi:ℂ)*I := by
  rw [negative_period_rectangle]
  exact (rectangle_inverse (-1-I) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

theorem correct_right_period :
    rectangularPeriod (fun z : ℂ=>(z-(1-I))⁻¹) 1 0 2 (-2) 0=(2*Real.pi:ℂ)*I := by
  rw [positive_period_rectangle]
  exact (rectangle_inverse (1-I) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

theorem wrong_left_sign_rejected :
    rectangularPeriod (fun z : ℂ=>(z-(-1-I))⁻¹) (-1) 0 2 (-2) 0≠ -(2*Real.pi:ℂ)*I := by
  rw [correct_left_period]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi
  linarith [Real.pi_pos]

theorem wrong_double_residue_rejected :
    rectangularPeriod (fun z : ℂ=>(z-(-1-I))⁻¹) (-1) 0 2 (-2) 0≠ (4*Real.pi:ℂ)*I := by
  rw [correct_left_period]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi
  linarith [Real.pi_pos]

end RWZ.SpectralOrdinaryNamed.Controls
