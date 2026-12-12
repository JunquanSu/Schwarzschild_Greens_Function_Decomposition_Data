import RWZ.SpecialFrequencySelection
import RWZ.SpecialFrequencySolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ
open Real Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def chDensity (L X : ℝ) : ℝ := 1/(specialXi L X)^2
noncomputable def chIntegral (L X : ℝ) : ℝ := ∫ u in Iic X, chDensity L u
noncomputable def chPhi (L X : ℝ) : ℂ := (specialXi L X:ℂ)/((L+1:ℝ):ℂ)
noncomputable def chPsi (L X : ℝ) : ℂ := chPhi L X*(chIntegral L X:ℂ)

theorem ch_phi_nonzero {L : ℝ} (hL : 6 ≤ L) (X : ℝ) : chPhi L X ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr (special_xi_positive hL X).ne')
    (Complex.ofReal_ne_zero.mpr (by linarith))

theorem ch_density_continuous {L : ℝ} (hL : 6 ≤ L) : Continuous (chDensity L) := by
  have hc : Continuous (specialXi L) := continuous_iff_continuousAt.mpr
    (fun X => (special_xi_derivative hL X).continuousAt)
  exact continuous_const.div (hc.pow 2) (fun X => pow_ne_zero _ (special_xi_positive hL X).ne')

theorem ch_density_expression {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    chDensity L X = Real.exp (2*darbouxGamma L*X)/(L-2+3*exteriorZ X)^2 := by
  have hp : L-2+3*exteriorZ X ≠ 0 := (darboux_denominator_positive hL (exterior_z_mem X).1).ne'
  have he : Real.exp (-darbouxGamma L*X)^2*Real.exp (2*darbouxGamma L*X) = 1 := by
    rw [←Real.exp_nat_mul, ←Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  unfold chDensity specialXi
  apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hp (Real.exp_ne_zero _)))
    (pow_ne_zero _ hp)).mpr
  rw [mul_pow]
  linear_combination -((L-2+3*exteriorZ X)^2)*he

theorem ch_density_bound {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    ‖chDensity L X‖ ≤ Real.exp (2*darbouxGamma L*X)/(L-2)^2 := by
  rw [ch_density_expression hL, Real.norm_of_nonneg (by positivity)]
  have hz := (exterior_z_mem X).1
  have hp : L-2 ≤ L-2+3*exteriorZ X := by linarith
  have hq : (L-2)^2 ≤ (L-2+3*exteriorZ X)^2 := by nlinarith
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by nlinarith) hq

theorem ch_density_integrable {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    IntegrableOn (chDensity L) (Iic X) := by
  have hi := (integrableOn_exp_mul_Iic
    (mul_pos (by norm_num : (0:ℝ)<2) (special_gamma_positive hL)) X).div_const ((L-2)^2)
  apply hi.mono' (ch_density_continuous hL).aestronglyMeasurable.restrict
  filter_upwards [] with u
  exact ch_density_bound hL u

theorem ch_integral_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (chIntegral L) (chDensity L X) X :=
  iic_primitive_derivative (ch_density_continuous hL) (ch_density_integrable hL) X

theorem ch_phi_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (chPhi L) (-physicalDarbouxU L X*chPhi L X) X := by
  convert ((special_xi_derivative hL X).ofReal_comp).div_const ((L+1:ℝ):ℂ) using 1
  dsimp [chPhi,physicalDarbouxU]
  push_cast
  ring

theorem ch_phi_equation {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (deriv (chPhi L))
      (((darbouxGamma L:ℂ)^2+(physicalRW L X:ℂ))*chPhi L X) X := by
  have hd : deriv (chPhi L) = fun X => ((deriv (specialXi L) X:ℝ):ℂ)/((L+1:ℝ):ℂ) := by
    funext Y
    rw [(ch_phi_derivative hL Y).deriv, (special_xi_derivative hL Y).deriv]
    dsimp [chPhi,physicalDarbouxU]
    push_cast
    ring
  rw [hd]
  convert ((special_xi_equation hL X).ofReal_comp).div_const ((L+1:ℝ):ℂ) using 1
  dsimp [chPhi]
  push_cast
  ring

theorem ch_psi_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (chPsi L)
      (-physicalDarbouxU L X*chPsi L X+chPhi L X*(chDensity L X:ℂ)) X := by
  convert (ch_phi_derivative hL X).mul ((ch_integral_derivative hL X).ofReal_comp) using 1
  dsimp [chPsi]
  ring

theorem ch_basis_wronskian {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    wronskian (chPhi L X) (deriv (chPhi L) X) (chPsi L X) (deriv (chPsi L) X) =
      1/(((L+1:ℝ):ℂ)^2) := by
  rw [(ch_phi_derivative hL X).deriv, (ch_psi_derivative hL X).deriv]
  have hx : (specialXi L X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive hL X).ne'
  have hp : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  calc
    _ = (chPhi L X)^2*(chDensity L X:ℂ) := by unfold wronskian; ring
    _ = _ := by
      dsimp [chPhi,chDensity]
      push_cast at hp ⊢
      field_simp [hx,hp]
      <;> ring

end RWZ
