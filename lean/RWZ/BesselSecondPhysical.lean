import RWZ.BesselSecondOrigin
import RWZ.BesselSecondContinuation

/-! Actual canonical Laplace-column Wronskian on Re z>0. The constant is
proved from the actual small-x Laplace limits, without a Frobenius identification. -/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

noncomputable def besselSecondPhysicalInvariant (z : ℂ) : ℂ :=
  z * (besselI1 z * (besselSecondLaplaceMoment 0 z + z * besselSecondLaplaceMoment 1 z) -
    besselI1First z * besselK1Laplace z)

theorem bessel_second_physical_invariant_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt besselSecondPhysicalInvariant 0 z := by
  have hn : z ≠ 0 := by intro heq; simp [heq] at hz
  have hK := bessel_K1_laplace_hasDerivAt hz
  have hK' := (bessel_second_laplace_moment_hasDerivAt 0 hz).add
    ((hasDerivAt_id z).mul (bessel_second_laplace_moment_hasDerivAt 1 hz))
  have h := (hasDerivAt_id z).mul (((bessel_I1_hasDerivAt z).mul hK').sub
    ((bessel_I1First_hasDerivAt z).mul hK))
  convert h using 1
  have hI := bessel_I1_modified_bessel_ode z
  have hL := bessel_K1_laplace_ode hz
  rw [bessel_I1_deriv_two, bessel_I1_deriv] at hI
  rw [bessel_K1_laplace_deriv_two hz, hK.deriv] at hL
  dsimp only [id]
  apply mul_left_cancel₀ hn
  linear_combination -(besselI1 z) * hL + besselK1Laplace z * hI

theorem bessel_second_right_half_convex : Convex ℝ {z : ℂ | 0 < z.re} := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).re
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases lt_or_eq_of_le ha with ha | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  · simp only [zero_add] at hab
    rw [hab]
    simpa using hy

theorem bessel_second_physical_invariant_const {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    besselSecondPhysicalInvariant z = besselSecondPhysicalInvariant w := by
  apply (isOpen_lt continuous_const Complex.continuous_re).is_const_of_deriv_eq_zero
    bessel_second_right_half_convex.isPreconnected
    (fun z hz => (bessel_second_physical_invariant_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (bessel_second_physical_invariant_hasDerivAt hz).deriv) hz hw

theorem bessel_second_ofReal_positive_punctured :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 0
    exact_mod_cast ne_of_gt hx

theorem bessel_second_physical_invariant_origin_limit :
    Tendsto (fun x : ℝ => besselSecondPhysicalInvariant (x : ℂ)) (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
  have hI := bessel_I1_regular_normalization.comp bessel_second_ofReal_positive_punctured
  have hIf : Tendsto (fun x : ℝ => besselI1First (x : ℂ)) (𝓝[>] 0) (𝓝 (1 / 2 : ℂ)) := by
    have h := (bessel_I1First_hasDerivAt (0 : ℂ)).continuousAt.tendsto.comp
      (bessel_second_ofReal_positive_punctured.mono_right nhdsWithin_le_nhds)
    simpa only [besselI1First, bessel_aux_zero, besselRegularAuxCoeff,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, zero_mul, add_zero,
      Nat.factorial_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
      inv_one, mul_one] using h
  have h := (hI.mul bessel_K1_laplace_deriv_pole_limit).sub (hIf.mul bessel_K1_laplace_pole_limit)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hz : 0 < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  rw [(bessel_K1_laplace_hasDerivAt hz).deriv]
  unfold besselSecondPhysicalInvariant
  field_simp [hn]
  ring

theorem bessel_second_physical_invariant {z : ℂ} (hz : 0 < z.re) :
    besselSecondPhysicalInvariant z = -1 := by
  have hconst : Tendsto (fun x : ℝ => besselSecondPhysicalInvariant (x : ℂ)) (𝓝[>] 0)
      (𝓝 (besselSecondPhysicalInvariant 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (bessel_second_physical_invariant_const
      (by norm_num : 0 < (1 : ℂ).re) (by simpa only [Complex.ofReal_re] using hx))
  have h := tendsto_nhds_unique hconst bessel_second_physical_invariant_origin_limit
  exact (bessel_second_physical_invariant_const hz (by norm_num : 0 < (1 : ℂ).re)).trans h

theorem bessel_K1_laplace_wronskian {z : ℂ} (hz : 0 < z.re) :
    besselSecondWronskian besselI1 besselK1Laplace z = -1 / z := by
  have hn : z ≠ 0 := by intro heq; simp [heq] at hz
  apply (eq_div_iff hn).2
  have h := bessel_second_physical_invariant hz
  unfold besselSecondPhysicalInvariant at h
  unfold besselSecondWronskian
  rw [(bessel_K1_laplace_hasDerivAt hz).deriv, bessel_I1_deriv]
  simpa only [mul_comm] using h

noncomputable def besselK1LaplaceState (z : ℂ) : ℂ := besselSecondSqrt z * besselK1Laplace z

theorem bessel_K1_laplace_state_wronskian {z : ℂ} (hz : 0 < z.re) :
    besselSecondWronskian besselSecondRegularState besselK1LaplaceState z = -1 := by
  have hs : z ∈ Complex.slitPlane := Or.inl hz
  have hI := (bessel_second_sqrt_hasDerivAt hs).mul (bessel_I1_hasDerivAt z)
  have hK := (bessel_second_sqrt_hasDerivAt hs).mul (bessel_K1_laplace_hasDerivAt hz)
  have hscale : besselSecondWronskian besselSecondRegularState besselK1LaplaceState z =
      besselSecondSqrt z ^ 2 * besselSecondWronskian besselI1 besselK1Laplace z := by
    unfold besselSecondWronskian
    rw [show deriv besselSecondRegularState z = _ from hI.deriv,
      show deriv besselK1LaplaceState z = _ from hK.deriv,
      (bessel_K1_laplace_hasDerivAt hz).deriv, bessel_I1_deriv]
    unfold besselSecondRegularState besselK1LaplaceState
    ring
  rw [hscale, bessel_second_sqrt_sq hs, bessel_K1_laplace_wronskian hz]
  field_simp [Complex.slitPlane_ne_zero hs]

end RWZ
