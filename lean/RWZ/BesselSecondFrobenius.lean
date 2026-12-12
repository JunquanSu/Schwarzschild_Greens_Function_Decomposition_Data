import RWZ.BesselSecondContinuation
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Source-normalized logarithmic Frobenius function

DLMF10.31.1 at n=1, with DLMF5.4.14, fixes the exact offset gamma-log2.
The physical Laplace/infinity identification is a separate obligation.
-/

namespace RWZ
open Complex Filter
open scoped Topology NNReal Real

theorem bessel_second_H_eq_harmonic (n : ℕ) : besselSecondH n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [besselSecondH]
  | succ n ih => simp [besselSecondH, harmonic_succ, ih]

noncomputable def besselSecondShifted (c z : ℂ) : ℂ := besselSecondAux z + c * besselI1 z

theorem bessel_second_shift_hasDerivAt (c : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselSecondShifted c) (besselSecondAuxFirst z + c * besselI1First z) z :=
  (bessel_second_aux_hasDerivAt hz).add ((bessel_I1_hasDerivAt z).const_mul c)

theorem bessel_second_shift_deriv_two (c : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (deriv (besselSecondShifted c)) z = besselSecondAuxSecond z + c * besselI1Second z := by
  have heq : deriv (besselSecondShifted c) =ᶠ[𝓝 z]
      (fun z => besselSecondAuxFirst z + c * besselI1First z) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with y hy
    exact (bessel_second_shift_hasDerivAt c hy).deriv
  exact heq.deriv_eq.trans (((bessel_second_aux_first_hasDerivAt hz).add
    ((bessel_I1First_hasDerivAt z).const_mul c)).deriv)

theorem bessel_second_shift_ode (c : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (besselSecondShifted c)) z + z * deriv (besselSecondShifted c) z -
      (z ^ 2 + 1) * besselSecondShifted c z = 0 := by
  have hJ := bessel_second_aux_ode hz
  have hI := bessel_I1_modified_bessel_ode z
  rw [bessel_second_aux_deriv_two hz, bessel_second_aux_deriv hz] at hJ
  rw [bessel_I1_deriv_two, bessel_I1_deriv] at hI
  rw [bessel_second_shift_deriv_two c hz, (bessel_second_shift_hasDerivAt c hz).deriv]
  unfold besselSecondShifted
  linear_combination hJ + c * hI

theorem bessel_second_shift_wronskian (c : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselI1 (besselSecondShifted c) z = -1 / z := by
  calc
    _ = besselSecondWronskian besselI1 besselSecondAux z := by
      unfold besselSecondWronskian
      rw [(bessel_second_shift_hasDerivAt c hz).deriv,
        bessel_second_aux_deriv hz, bessel_I1_deriv]
      unfold besselSecondShifted
      ring
    _ = _ := bessel_second_aux_wronskian hz

noncomputable def besselSecondDLMFShift : ℂ :=
  ((Real.eulerMascheroniConstant - Real.log 2 : ℝ) : ℂ)

/-- Exact DLMF-normalized Frobenius candidate; no infinity condition is assumed. -/
noncomputable def besselK1Frobenius : ℂ → ℂ := besselSecondShifted besselSecondDLMFShift

theorem bessel_K1_frobenius_ode {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv besselK1Frobenius) z + z * deriv besselK1Frobenius z -
      (z ^ 2 + 1) * besselK1Frobenius z = 0 :=
  bessel_second_shift_ode besselSecondDLMFShift hz

theorem bessel_K1_frobenius_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselI1 besselK1Frobenius z = -1 / z :=
  bessel_second_shift_wronskian besselSecondDLMFShift hz

theorem bessel_K1_frobenius_analytic : AnalyticOnNhd ℂ besselK1Frobenius Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  exact (bessel_second_shift_hasDerivAt besselSecondDLMFShift hz).differentiableAt.differentiableWithinAt

noncomputable def besselK1FrobeniusState (z : ℂ) : ℂ := besselSecondSqrt z * besselK1Frobenius z

theorem bessel_K1_frobenius_state_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselSecondRegularState besselK1FrobeniusState z = -1 := by
  have hI := (bessel_second_sqrt_hasDerivAt hz).mul (bessel_I1_hasDerivAt z)
  have hK := (bessel_second_sqrt_hasDerivAt hz).mul
    (bessel_second_shift_hasDerivAt besselSecondDLMFShift hz)
  have hscale : besselSecondWronskian besselSecondRegularState besselK1FrobeniusState z =
      besselSecondSqrt z ^ 2 * besselSecondWronskian besselI1 besselK1Frobenius z := by
    unfold besselSecondWronskian
    rw [show deriv besselSecondRegularState z = _ from hI.deriv,
      show deriv besselK1FrobeniusState z = _ from hK.deriv,
      show deriv besselK1Frobenius z = _ from
        (bessel_second_shift_hasDerivAt besselSecondDLMFShift hz).deriv, bessel_I1_deriv]
    unfold besselSecondRegularState besselK1FrobeniusState besselK1Frobenius
    ring
  rw [hscale, bessel_second_sqrt_sq hz, bessel_K1_frobenius_wronskian hz]
  field_simp [Complex.slitPlane_ne_zero hz]

theorem bessel_second_log_half {z : ℂ} (hz : z ≠ 0) :
    Complex.log (z / 2) = Complex.log z - (Real.log 2 : ℂ) := by
  have h := Complex.log_mul_ofReal (1 / 2 : ℝ) (by norm_num) z hz
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hh : Complex.log (z / 2) = (Real.log (1 / 2 : ℝ) : ℂ) + Complex.log z := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one_div] using h
  rw [hh, hhalf, Complex.ofReal_neg]
  ring

noncomputable def besselSecondDLMFCoeff (n : ℕ) : ℂ :=
  besselRegularAuxCoeff 0 n *
    ((besselSecondWeight n - 2 * Real.eulerMascheroniConstant : ℝ) : ℂ)

theorem bessel_second_DLMF_series (w : ℂ) :
    (∑' n : ℕ, besselSecondDLMFCoeff n * w ^ n) =
      besselSecondSeries 0 w - (2 * (Real.eulerMascheroniConstant : ℂ)) * besselRegularAux 0 w := by
  have ht : (fun n : ℕ => besselSecondDLMFCoeff n * w ^ n) =
      (fun n : ℕ => besselSecondCoeff 0 n * w ^ n -
        (2 * (Real.eulerMascheroniConstant : ℂ)) * (besselRegularAuxCoeff 0 n * w ^ n)) := by
    funext n
    simp only [besselSecondDLMFCoeff, besselSecondCoeff, Nat.add_zero,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [ht, (bessel_second_series_summable 0 w).tsum_sub
    ((bessel_aux_summable 0 w).mul_left (2 * (Real.eulerMascheroniConstant : ℂ))), tsum_mul_left]
  rfl

/-- Actual convergent DLMF10.31.1 series after its digamma special values are inserted. -/
theorem bessel_K1_frobenius_DLMF_formula {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselK1Frobenius z = z⁻¹ + Complex.log (z / 2) * besselI1 z -
      (z / 4) * (∑' n : ℕ, besselSecondDLMFCoeff n * (z ^ 2 / 4) ^ n) := by
  rw [bessel_second_DLMF_series, bessel_second_log_half (Complex.slitPlane_ne_zero hz)]
  unfold besselK1Frobenius besselSecondShifted besselSecondDLMFShift besselSecondAux
  push_cast
  rw [bessel_I1_eq_aux]
  ring

end RWZ
