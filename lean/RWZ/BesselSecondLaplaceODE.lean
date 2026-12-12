import RWZ.BesselSecondLaplace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Independent ODE for the actual Laplace object, using improper FTC and
proved endpoint limits. Source object: DLMF10.32.8 at order one. -/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

theorem bessel_second_laplace_term_tendsto (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (besselSecondLaplaceTerm n z) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp ((-z.re / 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (by linarith : -z.re / 2 < 0) tendsto_id)
  apply squeeze_zero_norm' _ (by simpa using he.const_mul (besselSecondExpConstant (n + 1) z.re))
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with t ht
  exact bessel_second_laplace_term_bound n hz le_rfl ht

noncomputable def besselSecondLaplaceBoundary (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * t) * ((t ^ 2 - 1 : ℝ) : ℂ) * (Real.sqrt (t ^ 2 - 1) : ℂ)

theorem bessel_second_laplace_boundary_eq (z : ℂ) (t : ℝ) :
    besselSecondLaplaceBoundary z t = besselSecondLaplaceTerm 2 z t - besselSecondLaplaceTerm 0 z t := by
  unfold besselSecondLaplaceBoundary besselSecondLaplaceTerm
  push_cast
  ring

theorem bessel_second_laplace_boundary_hasDerivAt (z : ℂ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (besselSecondLaplaceBoundary z)
      (-z * (besselSecondLaplaceTerm 2 z t - besselSecondLaplaceTerm 0 z t) -
        3 * besselSecondLaplaceTerm 1 z t) t := by
  have htpos : 0 < t ^ 2 - 1 := by nlinarith
  have hspos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.2 htpos
  have ha := (hasDerivAt_pow 2 t).sub_const 1
  have hs := (Real.hasDerivAt_sqrt (ne_of_gt htpos)).comp t ha
  have hE : HasDerivAt (fun s : ℝ => Complex.exp (-z * s))
      (Complex.exp (-z * t) * (-z)) t := by
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul (-z)).cexp
    simpa only [mul_one, id_eq, Complex.ofReal_one] using h
  have h := (hE.mul ha.ofReal_comp).mul hs.ofReal_comp
  convert h using 1
  unfold besselSecondLaplaceTerm
  have hs := Real.sq_sqrt htpos.le
  have hsC : ((Real.sqrt (t ^ 2 - 1) : ℂ)) ^ 2 = (t : ℂ) ^ 2 - 1 := by exact_mod_cast hs
  have hsN : (Real.sqrt (t ^ 2 - 1) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hspos
  push_cast
  simp only [neg_mul]
  field_simp [hsN]
  linear_combination (Complex.exp (-(z * t)) * (2 * (t : ℂ))) * hsC

theorem bessel_second_laplace_moment_relation {z : ℂ} (hz : 0 < z.re) :
    z * (besselSecondLaplaceMoment 2 z - besselSecondLaplaceMoment 0 z) +
      3 * besselSecondLaplaceMoment 1 z = 0 := by
  have h0 := bessel_second_laplace_integrable 0 hz
  have h1 := bessel_second_laplace_integrable 1 hz
  have h2 := bessel_second_laplace_integrable 2 hz
  have hcont : Continuous (besselSecondLaplaceBoundary z) := by
    unfold besselSecondLaplaceBoundary
    fun_prop
  have hlim : Tendsto (besselSecondLaplaceBoundary z) atTop (𝓝 0) := by
    have h := (bessel_second_laplace_term_tendsto 2 hz).sub (bessel_second_laplace_term_tendsto 0 hz)
    simpa only [← bessel_second_laplace_boundary_eq, sub_zero] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    (fun t ht => bessel_second_laplace_boundary_hasDerivAt z ht)
    (((h2.sub h0).const_mul (-z)).sub (h1.const_mul 3)) hlim
  change (∫ x : ℝ in Ioi 1,
    (-z * (besselSecondLaplaceTerm 2 z - besselSecondLaplaceTerm 0 z) x -
      3 * besselSecondLaplaceTerm 1 z x)) = _ at h
  rw [integral_sub ((h2.sub h0).const_mul (-z)) (h1.const_mul 3),
    integral_const_mul, integral_const_mul] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub h2 h0] at h
  change -z * (besselSecondLaplaceMoment 2 z - besselSecondLaplaceMoment 0 z) -
    3 * besselSecondLaplaceMoment 1 z = 0 - besselSecondLaplaceBoundary z 1 at h
  norm_num [besselSecondLaplaceBoundary] at h
  linear_combination -h

theorem bessel_K1_laplace_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt besselK1Laplace (besselSecondLaplaceMoment 0 z + z * besselSecondLaplaceMoment 1 z) z := by
  simpa only [one_mul, id_eq] using (hasDerivAt_id z).mul (bessel_second_laplace_moment_hasDerivAt 0 hz)

theorem bessel_K1_laplace_deriv_two {z : ℂ} (hz : 0 < z.re) :
    deriv (deriv besselK1Laplace) z = 2 * besselSecondLaplaceMoment 1 z + z * besselSecondLaplaceMoment 2 z := by
  have heq : deriv besselK1Laplace =ᶠ[𝓝 z]
      (fun z => besselSecondLaplaceMoment 0 z + z * besselSecondLaplaceMoment 1 z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with y hy
    exact (bessel_K1_laplace_hasDerivAt hy).deriv
  rw [heq.deriv_eq]
  have h := (bessel_second_laplace_moment_hasDerivAt 0 hz).add
    ((hasDerivAt_id z).mul (bessel_second_laplace_moment_hasDerivAt 1 hz))
  convert h.deriv using 1
  dsimp only [id]
  ring

theorem bessel_K1_laplace_ode {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv besselK1Laplace) z + z * deriv besselK1Laplace z -
      (z ^ 2 + 1) * besselK1Laplace z = 0 := by
  rw [bessel_K1_laplace_deriv_two hz, (bessel_K1_laplace_hasDerivAt hz).deriv]
  unfold besselK1Laplace
  linear_combination z ^ 2 * bessel_second_laplace_moment_relation hz

end RWZ
