import RWZ.BesselSecond

/-! Actual auxiliary logarithmic solution and normalized ordered Wronskian.
Primary conventions: DLMF10.31.1 and10.28.2. Infinity identification is separate. -/

namespace RWZ
open Complex Filter
open scoped Topology NNReal

noncomputable def besselSecondInvariant (w : ℂ) : ℂ :=
  -(besselRegularAux 0 w + w * besselRegularAux 1 w) + w * (besselRegularAux 0 w) ^ 2 +
    w ^ 2 * (besselRegularAux 1 w * besselSecondSeries 0 w -
      besselRegularAux 0 w * besselSecondSeries 1 w)

theorem bessel_second_invariant_hasDerivAt (w : ℂ) :
    HasDerivAt besselSecondInvariant 0 w := by
  have hA₀ := bessel_aux_hasDerivAt 0 w
  have hA₁ := bessel_aux_hasDerivAt 1 w
  have hB₀ := bessel_second_series_hasDerivAt 0 w
  have hB₁ := bessel_second_series_hasDerivAt 1 w
  have h := (((hA₀.add ((hasDerivAt_id w).mul hA₁)).neg).add
    ((hasDerivAt_id w).mul (hA₀.pow 2))).add
      ((hasDerivAt_pow 2 w).mul ((hA₁.mul hB₀).sub (hA₀.mul hB₁)))
  convert h using 1
  have hR : w * besselRegularAux 2 w + 2 * besselRegularAux 1 w -
      besselRegularAux 0 w = 0 := by rw [bessel_aux_recurrence w]; ring
  have hS := bessel_second_series_source w
  dsimp
  symm
  linear_combination (w * besselSecondSeries 0 w - 1) * hR - besselRegularAux 0 w * hS

theorem bessel_second_invariant (w : ℂ) : besselSecondInvariant w = -1 := by
  have heq := is_const_of_deriv_eq_zero
    (fun w => (bessel_second_invariant_hasDerivAt w).differentiableAt)
    (fun w => (bessel_second_invariant_hasDerivAt w).deriv) w 0
  rw [heq]
  norm_num [besselSecondInvariant, bessel_aux_zero, besselRegularAuxCoeff]

/-- Auxiliary logarithmic solution. The canonical DLMF offset is gamma-log2 times I₁. -/
noncomputable def besselSecondAux (z : ℂ) : ℂ :=
  z⁻¹ + Complex.log z * besselI1 z - (z / 4) * besselSecondSeries 0 (z ^ 2 / 4)

noncomputable def besselSecondAuxFirst (z : ℂ) : ℂ :=
  -(z ^ 2)⁻¹ + z⁻¹ * besselI1 z + Complex.log z * besselI1First z -
    ((1 / 4 : ℂ) * besselSecondSeries 0 (z ^ 2 / 4) +
      (z ^ 2 / 8) * besselSecondSeries 1 (z ^ 2 / 4))

noncomputable def besselSecondAuxSecond (z : ℂ) : ℂ :=
  2 / z ^ 3 - (z ^ 2)⁻¹ * besselI1 z + 2 * z⁻¹ * besselI1First z +
    Complex.log z * besselI1Second z -
      ((3 * z / 8) * besselSecondSeries 1 (z ^ 2 / 4) +
        (z ^ 3 / 16) * besselSecondSeries 2 (z ^ 2 / 4))

theorem bessel_second_aux_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt besselSecondAux (besselSecondAuxFirst z) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hB := (bessel_second_series_hasDerivAt 0 (z ^ 2 / 4)).comp z
    (bessel_quadratic_hasDerivAt z)
  have h := (((hasDerivAt_id z).inv hn).add ((Complex.hasDerivAt_log hz).mul
    (bessel_I1_hasDerivAt z))).sub (((hasDerivAt_id z).div_const 4).mul hB)
  convert h using 1
  dsimp [besselSecondAuxFirst]
  ring_nf

theorem bessel_second_aux_first_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt besselSecondAuxFirst (besselSecondAuxSecond z) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hB₀ := (bessel_second_series_hasDerivAt 0 (z ^ 2 / 4)).comp z
    (bessel_quadratic_hasDerivAt z)
  have hB₁ := (bessel_second_series_hasDerivAt 1 (z ^ 2 / 4)).comp z
    (bessel_quadratic_hasDerivAt z)
  have h := (((((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hn)).neg).add
    (((hasDerivAt_id z).inv hn).mul (bessel_I1_hasDerivAt z))).add
      ((Complex.hasDerivAt_log hz).mul (bessel_I1First_hasDerivAt z))).sub
        ((hB₀.const_mul (1 / 4 : ℂ)).add (((hasDerivAt_pow 2 z).div_const 8).mul hB₁))
  convert h using 1
  dsimp [besselSecondAuxSecond]
  ring_nf
  field_simp [hn]
  ring

theorem bessel_second_aux_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv besselSecondAux z = besselSecondAuxFirst z :=
  (bessel_second_aux_hasDerivAt hz).deriv

theorem bessel_second_aux_deriv_two {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (deriv besselSecondAux) z = besselSecondAuxSecond z := by
  have heq : deriv besselSecondAux =ᶠ[𝓝 z] besselSecondAuxFirst := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with y hy
    exact bessel_second_aux_deriv hy
  exact heq.deriv_eq.trans (bessel_second_aux_first_hasDerivAt hz).deriv

theorem bessel_second_aux_analytic : AnalyticOnNhd ℂ besselSecondAux Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  exact (bessel_second_aux_hasDerivAt hz).differentiableAt.differentiableWithinAt

theorem bessel_second_aux_ode {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv besselSecondAux) z + z * deriv besselSecondAux z -
      (z ^ 2 + 1) * besselSecondAux z = 0 := by
  have hn := Complex.slitPlane_ne_zero hz
  calc
    _ = (Complex.log z * z ^ 3 / 2) *
        ((z ^ 2 / 4) * besselRegularAux 2 (z ^ 2 / 4) +
          2 * besselRegularAux 1 (z ^ 2 / 4) - besselRegularAux 0 (z ^ 2 / 4)) -
      z * (((z ^ 2 / 4) ^ 2 * besselSecondSeries 2 (z ^ 2 / 4) +
        2 * (z ^ 2 / 4) * besselSecondSeries 1 (z ^ 2 / 4) -
          (z ^ 2 / 4) * besselSecondSeries 0 (z ^ 2 / 4)) -
            (2 * (z ^ 2 / 4) * besselRegularAux 1 (z ^ 2 / 4) +
              besselRegularAux 0 (z ^ 2 / 4) - 1)) := by
      rw [bessel_second_aux_deriv_two hz, bessel_second_aux_deriv hz]
      unfold besselSecondAuxSecond besselSecondAuxFirst besselSecondAux
      rw [bessel_I1_eq_aux]
      unfold besselI1First besselI1Second
      generalize besselRegularAux 0 (z ^ 2 / 4) = a
      generalize besselRegularAux 1 (z ^ 2 / 4) = b
      generalize besselRegularAux 2 (z ^ 2 / 4) = c
      generalize besselSecondSeries 0 (z ^ 2 / 4) = d
      generalize besselSecondSeries 1 (z ^ 2 / 4) = e
      generalize besselSecondSeries 2 (z ^ 2 / 4) = f
      generalize Complex.log z = l
      have hu : z * z⁻¹ = 1 := mul_inv_cancel₀ hn
      simp only [div_eq_mul_inv, inv_pow]
      linear_combination (z⁻¹ * (2 * z * z⁻¹ + 1) - z -
        z ^ 2 * a * z⁻¹ / 2 + z * a + z ^ 3 * b / 2) * hu
    _ = 0 := by
      rw [bessel_second_series_source, bessel_aux_recurrence (z ^ 2 / 4)]
      ring

noncomputable def besselSecondWronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

theorem bessel_second_aux_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselI1 besselSecondAux z = -1 / z := by
  have hn := Complex.slitPlane_ne_zero hz
  have h : z * besselSecondWronskian besselI1 besselSecondAux z =
      besselSecondInvariant (z ^ 2 / 4) := by
    unfold besselSecondWronskian
    rw [bessel_second_aux_deriv hz, bessel_I1_deriv]
    unfold besselSecondAuxFirst besselSecondAux besselSecondInvariant
    rw [bessel_I1_eq_aux]
    unfold besselI1First
    generalize besselRegularAux 0 (z ^ 2 / 4) = a
    generalize besselRegularAux 1 (z ^ 2 / 4) = b
    generalize besselSecondSeries 0 (z ^ 2 / 4) = d
    generalize besselSecondSeries 1 (z ^ 2 / 4) = e
    generalize Complex.log z = l
    have hu : z * z⁻¹ = 1 := mul_inv_cancel₀ hn
    simp only [div_eq_mul_inv, inv_pow]
    linear_combination (-(a * z * z⁻¹) / 2 - a - z ^ 2 * b / 4 + z ^ 2 * a ^ 2 / 4) * hu
  rw [bessel_second_invariant] at h
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using h

end RWZ
