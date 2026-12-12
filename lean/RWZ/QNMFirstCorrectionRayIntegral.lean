import RWZ.QNMFirstCorrectionRays
import RWZ.QNMFirstCorrectionCoefficient

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem upper_regular_square_integrable :
    IntegrableOn (fun y : ℝ=>regularSquareKernel (I*(y:ℂ))) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ=>(-(2*(π:ℂ))/besselSecondSqrt I)*(jOneDensity y:ℂ)) (Ioi 0) :=
    jOne_density_integrable.ofReal.const_mul _
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (regular_square_upper hy).symm

theorem lower_regular_square_integrable :
    IntegrableOn (fun y : ℝ=>regularSquareKernel (-I*(y:ℂ))) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ=>(-(2*(π:ℂ))/besselSecondSqrt (-I))*(jOneDensity y:ℂ)) (Ioi 0) :=
    jOne_density_integrable.ofReal.const_mul _
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (regular_square_lower hy).symm

theorem upper_regular_square_integral :
    (∫y : ℝ in Ioi 0,regularSquareKernel (I*(y:ℂ)))=
      (-(2*(π:ℂ))/besselSecondSqrt I)*(jOneIntegral:ℂ) := by
  calc
    _=∫y : ℝ in Ioi 0,(-(2*(π:ℂ))/besselSecondSqrt I)*(jOneDensity y:ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy=>regular_square_upper hy)
    _=_ := by rw [integral_const_mul];congr 1;exact integral_ofReal

theorem lower_regular_square_integral :
    (∫y : ℝ in Ioi 0,regularSquareKernel (-I*(y:ℂ)))=
      (-(2*(π:ℂ))/besselSecondSqrt (-I))*(jOneIntegral:ℂ) := by
  calc
    _=∫y : ℝ in Ioi 0,(-(2*(π:ℂ))/besselSecondSqrt (-I))*(jOneDensity y:ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy=>regular_square_lower hy)
    _=_ := by rw [integral_const_mul];congr 1;exact integral_ofReal

/-- Both actual rays are traversed DOWNWARD: +i infinity to 0 to -i infinity.
This is not yet a theorem identifying the shifted vertical contour. -/
noncomputable def regularDownwardRayIntegral : ℂ :=
  -I*((∫y : ℝ in Ioi 0,regularSquareKernel (I*(y:ℂ)))+
      (∫y : ℝ in Ioi 0,regularSquareKernel (-I*(y:ℂ))))

theorem regular_downward_ray_integral :
    regularDownwardRayIntegral=2*(π:ℂ)*I*(sqrt 2:ℂ)*(jOneIntegral:ℂ) := by
  unfold regularDownwardRayIntegral
  rw [upper_regular_square_integral,lower_regular_square_integral]
  calc
    _=2*(π:ℂ)*I*((besselSecondSqrt I)⁻¹+(besselSecondSqrt (-I))⁻¹)*(jOneIntegral:ℂ) := by ring
    _=_ := by rw [sqrt_ray_inverse_sum]

/-- Native phase and W=-2 normalization of the nonzero first-variation entry.
The actual physical transfer still requires the contour and endpoint theorems. -/
theorem first_ray_lower_entry (ell : ℕ) :
    -(I*(1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ)))/2*regularDownwardRayIntegral=
      2*(alpha ell:ℂ) := by
  rw [regular_downward_ray_integral]
  unfold alpha
  push_cast
  have hn : (sqrt 2:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  field_simp
  ring_nf
  simp [I_sq]

end RWZ.QNMFirstCorrection
