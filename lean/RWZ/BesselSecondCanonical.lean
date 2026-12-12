import RWZ.BesselSecondPhysical
import RWZ.BesselSecondFrobenius

/-! Canonical slit-plane continuation of the defining Laplace function.
The coefficient is an exact anchored Wronskian of actual functions;
global agreement is proved by actual ODEs and Cramer algebra, without a
zero-free regular-column hypothesis or a fitted coefficient. -/

namespace RWZ
open Complex Filter Set
open scoped Topology NNReal Real

noncomputable def besselSecondConnectionInvariant (z : ℂ) : ℂ :=
  z * (besselSecondAux z * (besselSecondLaplaceMoment 0 z + z * besselSecondLaplaceMoment 1 z) -
    besselSecondAuxFirst z * besselK1Laplace z)

theorem bessel_second_connection_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt besselSecondConnectionInvariant 0 z := by
  have hs : z ∈ Complex.slitPlane := Or.inl hz
  have hn := Complex.slitPlane_ne_zero hs
  have hK := bessel_K1_laplace_hasDerivAt hz
  have hKF := (bessel_second_laplace_moment_hasDerivAt 0 hz).add
    ((hasDerivAt_id z).mul (bessel_second_laplace_moment_hasDerivAt 1 hz))
  have h := (hasDerivAt_id z).mul (((bessel_second_aux_hasDerivAt hs).mul hKF).sub
    ((bessel_second_aux_first_hasDerivAt hs).mul hK))
  convert h using 1
  have hJ := bessel_second_aux_ode hs
  have hKODE := bessel_K1_laplace_ode hz
  rw [bessel_second_aux_deriv_two hs, bessel_second_aux_deriv hs] at hJ
  rw [bessel_K1_laplace_deriv_two hz, hK.deriv] at hKODE
  dsimp only [id]
  apply mul_left_cancel₀ hn
  linear_combination -(besselSecondAux z) * hKODE + besselK1Laplace z * hJ

theorem bessel_second_connection_const {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    besselSecondConnectionInvariant z = besselSecondConnectionInvariant w := by
  apply (isOpen_lt continuous_const Complex.continuous_re).is_const_of_deriv_eq_zero
    bessel_second_right_half_convex.isPreconnected
    (fun z hz => (bessel_second_connection_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (bessel_second_connection_hasDerivAt hz).deriv) hz hw

theorem bessel_second_connection_cramer {z : ℂ} (hz : 0 < z.re) :
    besselK1Laplace z = besselSecondAux z + besselSecondConnectionInvariant z * besselI1 z := by
  have hs : z ∈ Complex.slitPlane := Or.inl hz
  have hn := Complex.slitPlane_ne_zero hs
  have hJ : z * besselSecondWronskian besselI1 besselSecondAux z = -1 := by
    rw [bessel_second_aux_wronskian hs]
    field_simp [hn]
  have hK : z * besselSecondWronskian besselI1 besselK1Laplace z = -1 := by
    rw [bessel_K1_laplace_wronskian hz]
    field_simp [hn]
  unfold besselSecondWronskian at hJ hK
  rw [bessel_second_aux_deriv hs, bessel_I1_deriv] at hJ
  rw [(bessel_K1_laplace_hasDerivAt hz).deriv, bessel_I1_deriv] at hK
  unfold besselSecondConnectionInvariant
  linear_combination -(besselSecondAux z) * hK + besselK1Laplace z * hJ

/-- Exact scalar fixed by the actual defining Laplace integral at anchor one. -/
noncomputable def besselSecondPhysicalShift : ℂ := besselSecondConnectionInvariant 1

theorem bessel_second_physical_shift_explicit :
    besselSecondPhysicalShift =
      (2 - besselI1 1 + besselSecondSeries 1 (1 / 4) / 8) * besselSecondLaplaceMoment 0 1 +
        (1 - besselSecondSeries 0 (1 / 4) / 4) * besselSecondLaplaceMoment 1 1 := by
  unfold besselSecondPhysicalShift besselSecondConnectionInvariant
    besselSecondAux besselSecondAuxFirst besselK1Laplace
  norm_num
  ring

noncomputable def besselK1Canonical : ℂ → ℂ := besselSecondShifted besselSecondPhysicalShift

theorem bessel_K1_canonical_eq_laplace {z : ℂ} (hz : 0 < z.re) :
    besselK1Canonical z = besselK1Laplace z := by
  unfold besselK1Canonical besselSecondShifted besselSecondPhysicalShift
  rw [bessel_second_connection_cramer hz,
    bessel_second_connection_const hz (by norm_num : 0 < (1 : ℂ).re)]

theorem bessel_K1_canonical_analytic : AnalyticOnNhd ℂ besselK1Canonical Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  exact (bessel_second_shift_hasDerivAt besselSecondPhysicalShift hz).differentiableAt.differentiableWithinAt

theorem bessel_K1_canonical_ode {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv besselK1Canonical) z + z * deriv besselK1Canonical z -
      (z ^ 2 + 1) * besselK1Canonical z = 0 :=
  bessel_second_shift_ode besselSecondPhysicalShift hz

theorem bessel_K1_canonical_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselI1 besselK1Canonical z = -1 / z :=
  bessel_second_shift_wronskian besselSecondPhysicalShift hz

theorem bessel_K1_canonical_laplace_deriv {z : ℂ} (hz : 0 < z.re) :
    deriv besselK1Canonical z = deriv besselK1Laplace z := by
  have heq : besselK1Canonical =ᶠ[𝓝 z] besselK1Laplace := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with y hy
    exact bessel_K1_canonical_eq_laplace hy
  exact heq.deriv_eq

theorem bessel_K1_canonical_bound {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ z.re) :
    ‖besselK1Canonical z‖ ≤ ‖z‖ * (4 / r ^ 2) * Real.exp (-r / 2) := by
  rw [bessel_K1_canonical_eq_laplace (lt_of_lt_of_le hr hz)]
  exact bessel_K1_laplace_bound hr hz

theorem bessel_K1_canonical_deriv_bound {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ z.re) :
    ‖deriv besselK1Canonical z‖ ≤
      (4 / r ^ 2 + 16 * ‖z‖ / r ^ 3) * Real.exp (-r / 2) := by
  rw [bessel_K1_canonical_laplace_deriv (lt_of_lt_of_le hr hz),
    (bessel_K1_laplace_hasDerivAt (lt_of_lt_of_le hr hz)).deriv]
  have h0 := bessel_second_laplace_moment_bound 0 hr hz
  have h1 := bessel_second_laplace_moment_bound 1 hr hz
  calc
    _ ≤ ‖besselSecondLaplaceMoment 0 z‖ + ‖z‖ * ‖besselSecondLaplaceMoment 1 z‖ := by
      simpa only [norm_mul] using norm_add_le (besselSecondLaplaceMoment 0 z)
        (z * besselSecondLaplaceMoment 1 z)
    _ ≤ _ := add_le_add h0 (mul_le_mul_of_nonneg_left h1 (norm_nonneg z))
    _ = _ := by
      unfold besselSecondExpConstant
      norm_num
      field_simp [hr.ne']
      ring

theorem bessel_K1_canonical_positive_unit_limit :
    Tendsto (fun x : ℝ => (Real.exp x * Real.sqrt x : ℂ) * besselK1Canonical (x : ℂ))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) : ℂ)) := by
  apply bessel_K1_laplace_positive_unit_limit.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  rw [bessel_K1_canonical_eq_laplace (by simpa only [Complex.ofReal_re] using hx)]

noncomputable def besselK1CanonicalLogLift (w : ℂ) : ℂ :=
  besselSecondLogLift w + besselSecondPhysicalShift * besselI1 (Complex.exp w)

theorem bessel_K1_canonical_lift_analytic (w : ℂ) : AnalyticAt ℂ besselK1CanonicalLogLift w := by
  have hd : DifferentiableOn ℂ besselK1CanonicalLogLift univ := by
    intro v _
    have hI := (bessel_I1_analytic (Complex.exp v)).differentiableAt.comp v
      (Complex.differentiable_exp v)
    exact ((bessel_second_lift_analytic v).differentiableAt.add
      (hI.const_mul besselSecondPhysicalShift)).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_univ w (mem_univ w)

theorem bessel_K1_canonical_lift_principal {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselK1CanonicalLogLift (Complex.log z) = besselK1Canonical z := by
  unfold besselK1CanonicalLogLift besselK1Canonical besselSecondShifted
  rw [bessel_second_lift_principal hz, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem bessel_K1_canonical_full_jump (w : ℂ) :
    besselK1CanonicalLogLift (w + 2 * Real.pi * Complex.I) = besselK1CanonicalLogLift w +
      (2 * Real.pi * Complex.I) * besselI1 (Complex.exp w) := by
  unfold besselK1CanonicalLogLift
  rw [bessel_second_lift_full_jump, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  ring

theorem bessel_K1_canonical_half_jump (w : ℂ) :
    besselK1CanonicalLogLift (w + Real.pi * Complex.I) = -besselK1CanonicalLogLift w -
      (Real.pi * Complex.I) * besselI1 (Complex.exp w) := by
  unfold besselK1CanonicalLogLift
  rw [bessel_second_lift_half_jump, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
    bessel_second_I1_odd]
  ring

noncomputable def besselK1CanonicalState (z : ℂ) : ℂ := besselSecondSqrt z * besselK1Canonical z

theorem bessel_K1_canonical_state_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselSecondRegularState besselK1CanonicalState z = -1 := by
  have hI := (bessel_second_sqrt_hasDerivAt hz).mul (bessel_I1_hasDerivAt z)
  have hK := (bessel_second_sqrt_hasDerivAt hz).mul
    (bessel_second_shift_hasDerivAt besselSecondPhysicalShift hz)
  have hscale : besselSecondWronskian besselSecondRegularState besselK1CanonicalState z =
      besselSecondSqrt z ^ 2 * besselSecondWronskian besselI1 besselK1Canonical z := by
    unfold besselSecondWronskian
    rw [show deriv besselSecondRegularState z = _ from hI.deriv,
      show deriv besselK1CanonicalState z = _ from hK.deriv,
      show deriv besselK1Canonical z = _ from
        (bessel_second_shift_hasDerivAt besselSecondPhysicalShift hz).deriv, bessel_I1_deriv]
    unfold besselSecondRegularState besselK1CanonicalState besselK1Canonical
    ring
  rw [hscale, bessel_second_sqrt_sq hz, bessel_K1_canonical_wronskian hz]
  field_simp [Complex.slitPlane_ne_zero hz]

end RWZ
