import RWZ.GreenKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual finite-cutoff integral action of the classical radial kernel.
The source equation is derived by FTC and Wronskian normalization.
This is not identification with the nonzero-potential whole-line Born sum.
-/
namespace RWZ.GreenKernel
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
variable {A : ℝ → ℂ}

noncomputable def finiteAction (H U : ClassicalSolution A)
    (f : ℝ → ℂ) (a b x : ℝ) : ℂ :=
  (U.value x * (∫ t in a..x, H.value t * f t) +
    H.value x * (∫ t in x..b, U.value t * f t)) / denominator H U

noncomputable def finiteActionFirst (H U : ClassicalSolution A)
    (f : ℝ → ℂ) (a b x : ℝ) : ℂ :=
  (deriv U.value x * (∫ t in a..x, H.value t * f t) +
    deriv H.value x * (∫ t in x..b, U.value t * f t)) / denominator H U

theorem finiteAction_hasDeriv (H U : ClassicalSolution A)
    {f : ℝ → ℂ} (hf : Continuous f) (a b x : ℝ) :
    HasDerivAt (finiteAction H U f a b) (finiteActionFirst H U f a b x) x := by
  have hL := ((H.regularity.continuous.mul hf).integral_hasStrictDerivAt a x).hasDerivAt
  have hR : HasDerivAt (fun z => ∫ t in z..b, U.value t * f t)
      (-(U.value x * f x)) x := by
    simpa only [← integral_symm] using
      ((U.regularity.continuous.mul hf).integral_hasStrictDerivAt b x).hasDerivAt.neg
  have hd := (((U.hasDeriv_value x).mul hL).add
    ((H.hasDeriv_value x).mul hR)).div_const (denominator H U)
  apply hd.congr_deriv
  dsimp [finiteActionFirst]
  ring

theorem finiteActionFirst_hasDeriv (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) {f : ℝ → ℂ} (hf : Continuous f) (a b x : ℝ) :
    HasDerivAt (finiteActionFirst H U f a b)
      (A x * finiteAction H U f a b x + f x) x := by
  have hL := ((H.regularity.continuous.mul hf).integral_hasStrictDerivAt a x).hasDerivAt
  have hR : HasDerivAt (fun z => ∫ t in z..b, U.value t * f t)
      (-(U.value x * f x)) x := by
    simpa only [← integral_symm] using
      ((U.regularity.continuous.mul hf).integral_hasStrictDerivAt b x).hasDerivAt.neg
  have hd := (((U.hasDeriv_first x).mul hL).add
    ((H.hasDeriv_first x).mul hR)).div_const (denominator H U)
  apply hd.congr_deriv
  calc
    _ = A x * finiteAction H U f a b x +
        (wronskianAt H U x / denominator H U) * f x := by
      dsimp [finiteAction, wronskianAt, RWZ.wronskian]
      ring
    _ = _ := by rw [wronskianAt_eq_denominator, div_self hW, one_mul]

/-- The inhomogeneous equation follows from differentiating the actual action. -/
theorem finiteAction_ode (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) {f : ℝ → ℂ} (hf : Continuous f) (a b x : ℝ) :
    deriv (deriv (finiteAction H U f a b)) x =
      A x * finiteAction H U f a b x + f x := by
  have hfirst : deriv (finiteAction H U f a b) = finiteActionFirst H U f a b :=
    funext (fun z => (finiteAction_hasDeriv H U hf a b z).deriv)
  rw [hfirst]
  exact (finiteActionFirst_hasDeriv H U hW hf a b x).deriv

noncomputable def finiteKernelIntegral (H U : ClassicalSolution A)
    (f : ℝ → ℂ) (a b x : ℝ) : ℂ :=
  ∫ t in a..b, radialKernel H U x t * f t

/-- Splitting the actual kernel integral at its source gives the FTC formula. -/
theorem finiteKernelIntegral_eq_action (H U : ClassicalSolution A)
    {f : ℝ → ℂ} (hf : Continuous f) {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    finiteKernelIntegral H U f a b x = finiteAction H U f a b x := by
  have hc : Continuous (fun t => radialKernel H U x t * f t) :=
    ((radialKernel_continuous H U).comp (continuous_const.prodMk continuous_id)).mul hf
  have hL : (∫ t in a..x, radialKernel H U x t * f t) =
      U.value x * (∫ t in a..x, H.value t * f t) / denominator H U := by
    calc
      _ = ∫ t in a..x, U.value x * (H.value t * f t) / denominator H U := by
        apply integral_congr
        intro t ht
        rw [uIcc_of_le ha] at ht
        change kernel H.value U.value (denominator H U) x t * f t =
          U.value x * (H.value t * f t) / denominator H U
        rw [kernel_of_ge _ _ _ ht.2]
        ring
      _ = _ := by rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have hR : (∫ t in x..b, radialKernel H U x t * f t) =
      H.value x * (∫ t in x..b, U.value t * f t) / denominator H U := by
    calc
      _ = ∫ t in x..b, H.value x * (U.value t * f t) / denominator H U := by
        apply integral_congr
        intro t ht
        rw [uIcc_of_le hb] at ht
        change kernel H.value U.value (denominator H U) x t * f t =
          H.value x * (U.value t * f t) / denominator H U
        rw [kernel_of_le _ _ _ ht.1]
        ring
      _ = _ := by rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  unfold finiteKernelIntegral finiteAction
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a x)
    (hc.intervalIntegrable x b), hL, hR]
  ring

/-- Exact source equation for the actual finite-cutoff kernel integral,
at every interior observation point. No integral equation is a hypothesis. -/
theorem finiteKernelIntegral_ode (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) {f : ℝ → ℂ} (hf : Continuous f)
    {a b x : ℝ} (ha : a < x) (hb : x < b) :
    deriv (deriv (finiteKernelIntegral H U f a b)) x =
      A x * finiteKernelIntegral H U f a b x + f x := by
  have he : finiteKernelIntegral H U f a b =ᶠ[𝓝 x] finiteAction H U f a b := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo a b from ⟨ha,hb⟩)] with z hz
    exact finiteKernelIntegral_eq_action H U hf hz.1.le hz.2.le
  rw [he.deriv.deriv_eq, he.eq_of_nhds, finiteAction_ode H U hW hf]

theorem finiteKernelIntegral_frequency_ode (k : ℂ) (Q : ℝ → ℂ)
    (H U : ClassicalSolution (fun x => Q x - k ^ 2))
    (hW : denominator H U ≠ 0) {f : ℝ → ℂ} (hf : Continuous f)
    {a b x : ℝ} (ha : a < x) (hb : x < b) :
    deriv (deriv (finiteKernelIntegral H U f a b)) x +
      (k ^ 2 - Q x) * finiteKernelIntegral H U f a b x = f x := by
  rw [finiteKernelIntegral_ode H U hW hf ha hb]
  ring

end RWZ.GreenKernel

#print axioms RWZ.GreenKernel.finiteKernelIntegral_eq_action
#print axioms RWZ.GreenKernel.finiteKernelIntegral_frequency_ode
