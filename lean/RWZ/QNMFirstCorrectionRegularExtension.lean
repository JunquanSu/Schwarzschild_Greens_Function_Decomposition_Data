import RWZ.QNMFirstCorrectionRays
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def regularSquareExtension (z : ℂ) : ℂ :=
  (π:ℂ)/2*z*(z^(1/2:ℂ))*(besselRegularAux 0 (z^2/4))^2

theorem regular_square_extension_eq {z : ℂ} (hz : 0≤z.re) :
    regularSquareKernel z=regularSquareExtension z := by
  by_cases h0 : z=0
  · simp [h0,regularSquareKernel,regularSquareExtension,besselSecondScaledRegularState,
      besselSecondRegularState,bessel_I1_zero]
  have hs : z∈Complex.slitPlane := by
    by_cases hp : 0<z.re
    · exact Or.inl hp
    · right
      intro hi
      apply h0
      apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im]
      · linarith
      · exact hi
  have hroot : z^(1/2:ℂ)=besselSecondSqrt z := by
    rw [Complex.cpow_def_of_ne_zero h0]
    unfold besselSecondSqrt
    congr 1
    ring
  rw [regular_square_kernel hs]
  unfold regularSquareExtension
  rw [hroot,bessel_I1_eq_aux]
  have hn : besselSecondSqrt z≠0 := Complex.exp_ne_zero _
  have hsq := bessel_second_sqrt_sq hs
  change 2*(π:ℂ)*(z/2*besselRegularAux 0 (z^2/4))^2/besselSecondSqrt z=_
  generalize besselRegularAux 0 (z^2/4)=A
  field_simp [hn]
  ring_nf
  rw [hsq]
  ring

theorem regular_square_continuous_closed_right :
    ContinuousOn regularSquareKernel {z : ℂ|0≤z.re} := by
  have he : ContinuousOn regularSquareExtension {z : ℂ|0≤z.re} := by
    intro z hz
    have hp : ContinuousAt (fun z : ℂ=>z^(1/2:ℂ)) z :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz) (by norm_num)
    have hzmap : ContinuousAt (fun z : ℂ=>z^2/4) z := by fun_prop
    have ha : ContinuousAt ((besselRegularAux 0) ∘ (fun z : ℂ=>z^2/4)) z :=
      ContinuousAt.comp (f:=fun z : ℂ=>z^2/4) (g:=besselRegularAux 0)
        (bessel_aux_analytic 0 (z^2/4)).continuousAt hzmap
    have hc : ContinuousAt (fun z : ℂ=>(π:ℂ)/2*z) z := continuousAt_const.mul continuousAt_id
    have hh : ContinuousAt (fun z : ℂ=>(π:ℂ)/2*z*(z^(1/2:ℂ))*(besselRegularAux 0 (z^2/4))^2) z :=
      (hc.mul hp).mul (ha.pow 2)
    exact hh.continuousWithinAt
  exact he.congr (fun z hz=>regular_square_extension_eq hz)

theorem regular_square_differentiable_right {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ regularSquareKernel z := by
  have hs : z∈Complex.slitPlane := Or.inl hz
  have hsqrt := (bessel_second_sqrt_hasDerivAt hs).differentiableAt
  have hu : DifferentiableAt ℂ besselSecondScaledRegularState z := by
    unfold besselSecondScaledRegularState besselSecondRegularState
    exact (hsqrt.mul (bessel_I1_analytic z).differentiableAt).const_mul _
  exact (hu.pow 2).div (hsqrt.pow 3) (pow_ne_zero _ (Complex.exp_ne_zero _))

end RWZ.QNMFirstCorrection
