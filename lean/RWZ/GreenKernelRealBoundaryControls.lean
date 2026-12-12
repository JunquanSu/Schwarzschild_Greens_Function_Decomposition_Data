import RWZ.GreenKernelRealBoundaryKernel
import RWZ.GreenKernelVolterraControls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ.GreenKernel.RealBoundary.Controls
open Set Filter MeasureTheory
open scoped Topology

theorem imaginary_parameter_nonzero {beta : ℝ} (hb : beta ≠ 0) :
    Complex.I*(beta:ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)

theorem free_denominator {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) :
    denominator (Volt.inClassical hs.ge hs0 (V:=fun _=>0) (by simp) continuous_const)
      (Volt.upClassical hs.ge hs0 (V:=fun _=>0) (by simp) continuous_const) = -2*s := by
  have hf : complexHorizonIN (fun _=>0) s = fun X : ℝ => Complex.exp (s*(X:ℂ)) :=
    funext (Volt.Controls.free_actual_IN s)
  have hu : (Volt.upClassical hs.ge hs0 (V:=fun _=>0) (by simp) continuous_const).value =
      fun X : ℝ => Complex.exp ((-s)*(X:ℂ)) := by
    funext X
    change complexHorizonIN (fun _=>0) s (-X) = _
    rw [Volt.Controls.free_actual_IN]
    congr 1
    push_cast
    ring
  change RWZ.wronskian (complexHorizonIN (fun _=>0) s 0)
    (deriv (complexHorizonIN (fun _=>0) s) 0) _ _ = _
  rw [hf,hu,(complex_horizon_exp_derivative s 0).deriv,
    (complex_horizon_exp_derivative (-s) 0).deriv]
  simp [RWZ.wronskian]
  ring

/-- An actual everywhere negative, continuous L1 potential. -/
noncomputable def attractive (X : ℝ) : ℝ := -(1+X^2)⁻¹

theorem attractive_integrable : Integrable attractive :=
  integrable_inv_one_add_sq.neg

theorem attractive_continuous : Continuous attractive := by
  apply Continuous.neg
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun X => by positivity)

theorem attractive_negative (X : ℝ) : attractive X < 0 := by
  unfold attractive
  have hp : (0:ℝ) < (1+X^2)⁻¹ := by positivity
  linarith

theorem attractive_currents {beta : ℝ} (hb : beta ≠ 0) (X : ℝ) :
    current (complexHorizonIN attractive (Complex.I*(beta:ℂ)))
        (deriv (complexHorizonIN attractive (Complex.I*(beta:ℂ)))) X = beta ∧
    current (Volt.upClassical (s:=Complex.I*(beta:ℂ)) (by simp)
        (imaginary_parameter_nonzero hb) attractive_integrable attractive_continuous).value
      (deriv (Volt.upClassical (s:=Complex.I*(beta:ℂ)) (by simp)
        (imaginary_parameter_nonzero hb) attractive_integrable attractive_continuous).value) X = -beta := by
  constructor
  · simpa using in_current (s:=Complex.I*(beta:ℂ)) (by simp)
      (imaginary_parameter_nonzero hb) attractive_integrable attractive_continuous X
  · simpa using up_current (s:=Complex.I*(beta:ℂ)) (by simp)
      (imaginary_parameter_nonzero hb) attractive_integrable attractive_continuous X

theorem attractive_W_nonzero {beta : ℝ} (hb : beta ≠ 0) :
    denominator
      (Volt.inClassical (s:=Complex.I*(beta:ℂ)) (by simp)
        (imaginary_parameter_nonzero hb) attractive_integrable attractive_continuous)
      (Volt.upClassical (s:=Complex.I*(beta:ℂ)) (by simp)
        (imaginary_parameter_nonzero hb) attractive_integrable attractive_continuous) ≠ 0 :=
  constructed_W_nonzero (by simp) (imaginary_parameter_nonzero hb)
    attractive_integrable attractive_continuous

/-- The sign is Im(s), not |Im(s)|, and the current has no extra factor 2. -/
theorem negative_beta_wrong_currents_rejected (X : ℝ) :
    current (complexHorizonIN attractive (Complex.I*(-3:ℂ)))
        (deriv (complexHorizonIN attractive (Complex.I*(-3:ℂ)))) X ≠ 3 ∧
    current (complexHorizonIN attractive (Complex.I*(-3:ℂ)))
        (deriv (complexHorizonIN attractive (Complex.I*(-3:ℂ)))) X ≠ -6 := by
  have hc := (attractive_currents (beta:=-3) (by norm_num) X).1
  norm_num at hc ⊢
  constructor <;> linarith

theorem wrong_source_sign_rejected (Y : ℝ) :
    derivWithin (fun X => kernel
        (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          attractive_integrable attractive_continuous).value
        (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          attractive_integrable attractive_continuous).value
        (-denominator
          (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
            attractive_integrable attractive_continuous)
          (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
            attractive_integrable attractive_continuous)) X Y) (Ici Y) Y -
      derivWithin (fun X => kernel
        (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          attractive_integrable attractive_continuous).value
        (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          attractive_integrable attractive_continuous).value
        (-denominator
          (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
            attractive_integrable attractive_continuous)
          (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
            attractive_integrable attractive_continuous)) X Y) (Iic Y) Y ≠ 1 :=
  reversed_denominator_not_unit_jump _ _
    (constructed_W_nonzero (by norm_num) Complex.I_ne_zero
      attractive_integrable attractive_continuous) Y

theorem wrong_source_factor_rejected (Y : ℝ) :
    let H := Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
      attractive_integrable attractive_continuous
    let U := Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
      attractive_integrable attractive_continuous
    derivWithin (fun X => kernel H.value U.value (2*denominator H U) X Y) (Ici Y) Y -
      derivWithin (fun X => kernel H.value U.value (2*denominator H U) X Y) (Iic Y) Y ≠ 1 := by
  dsimp only
  let H := Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
    attractive_integrable attractive_continuous
  let U := Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
    attractive_integrable attractive_continuous
  change derivWithin (fun X => kernel H.value U.value (2*denominator H U) X Y) (Ici Y) Y -
    derivWithin (fun X => kernel H.value U.value (2*denominator H U) X Y) (Iic Y) Y ≠ 1
  rw [kernel_derivWithin_right _ (U.hasDeriv_value Y),
    kernel_derivWithin_left _ (H.hasDeriv_value Y)]
  have hW : denominator H U ≠ 0 := constructed_W_nonzero (by norm_num) Complex.I_ne_zero
    attractive_integrable attractive_continuous
  have hj : H.value Y*deriv U.value Y/(2*denominator H U)-
      deriv H.value Y*U.value Y/(2*denominator H U) = (1/2:ℂ) := by
    calc
      _ = wronskianAt H U Y/(2*denominator H U) := by
        dsimp [wronskianAt,RWZ.wronskian]
        ring
      _ = _ := by rw [wronskianAt_eq_denominator]; field_simp; ring
  rw [hj]
  norm_num

theorem wrong_reversed_basis_sign_rejected (X : ℝ) :
    RWZ.wronskian
      ((Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
        attractive_integrable attractive_continuous).value X)
      (deriv (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
        attractive_integrable attractive_continuous).value X)
      ((Volt.upClassical (s:=-Complex.I) (by norm_num) (neg_ne_zero.mpr Complex.I_ne_zero)
        attractive_integrable attractive_continuous).value X)
      (deriv (Volt.upClassical (s:=-Complex.I) (by norm_num) (neg_ne_zero.mpr Complex.I_ne_zero)
        attractive_integrable attractive_continuous).value X) ≠ -2*Complex.I := by
  rw [right_basis_wronskian_reversed (by norm_num) Complex.I_ne_zero]
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem RW_real_boundary_source (Y : ℝ) :
    derivWithin (fun X => radialKernel
        (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1)
        (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1) X Y) (Ici Y) Y -
      derivWithin (fun X => radialKernel
        (Volt.inClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1)
        (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1) X Y) (Iic Y) Y = 1 :=
  physical_closed_kernel_jump .axial 2 (by decide) (by norm_num) Complex.I_ne_zero Y

end RWZ.GreenKernel.RealBoundary.Controls

#print axioms RWZ.GreenKernel.RealBoundary.Controls.free_denominator
#print axioms RWZ.GreenKernel.RealBoundary.Controls.attractive_W_nonzero
#print axioms RWZ.GreenKernel.RealBoundary.Controls.negative_beta_wrong_currents_rejected
#print axioms RWZ.GreenKernel.RealBoundary.Controls.wrong_source_sign_rejected
#print axioms RWZ.GreenKernel.RealBoundary.Controls.wrong_source_factor_rejected
#print axioms RWZ.GreenKernel.RealBoundary.Controls.wrong_reversed_basis_sign_rejected
#print axioms RWZ.GreenKernel.RealBoundary.Controls.RW_real_boundary_source
