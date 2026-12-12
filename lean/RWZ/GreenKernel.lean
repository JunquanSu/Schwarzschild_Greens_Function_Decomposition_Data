import RWZ.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Classical frequency-domain Green kernel on the real tortoise line.
The inputs are C² homogeneous solutions and their scalar radial ODE,
not a Green kernel, jump formula, inverse identity or asymptotic bound.
The Wronskian convention is the existing RWZ.wronskian.
-/
namespace RWZ.GreenKernel
open Set Filter
open scoped Topology

/-- The explicit two-solution quotient, with a constant denominator. -/
noncomputable def kernel (H U : ℝ → ℂ) (W : ℂ) (x y : ℝ) : ℂ :=
  H (min x y) * U (max x y) / W

theorem kernel_of_le (H U : ℝ → ℂ) (W : ℂ) {x y : ℝ} (h : x ≤ y) :
    kernel H U W x y = H x * U y / W := by
  simp [kernel, min_eq_left h, max_eq_right h]

theorem kernel_of_ge (H U : ℝ → ℂ) (W : ℂ) {x y : ℝ} (h : y ≤ x) :
    kernel H U W x y = H y * U x / W := by
  simp [kernel, min_eq_right h, max_eq_left h]

theorem kernel_diagonal (H U : ℝ → ℂ) (W : ℂ) (y : ℝ) :
    kernel H U W y y = H y * U y / W := by
  simp [kernel]

theorem kernel_reciprocity (H U : ℝ → ℂ) (W : ℂ) (x y : ℝ) :
    kernel H U W x y = kernel H U W y x := by
  simp only [kernel, min_comm x y, max_comm x y]

theorem kernel_continuous {H U : ℝ → ℂ} (hH : Continuous H)
    (hU : Continuous U) (W : ℂ) :
    Continuous (fun p : ℝ × ℝ => kernel H U W p.1 p.2) := by
  exact ((hH.comp (continuous_fst.min continuous_snd)).mul
    (hU.comp (continuous_fst.max continuous_snd))).div_const W

theorem kernel_hasDerivWithinAt_left {H U : ℝ → ℂ} (W : ℂ)
    {y : ℝ} {dH : ℂ} (hH : HasDerivAt H dH y) :
    HasDerivWithinAt (fun x => kernel H U W x y)
      (dH * U y / W) (Iic y) y := by
  exact ((hH.mul_const (U y)).div_const W).hasDerivWithinAt.congr_of_mem
    (fun z hz => kernel_of_le H U W hz) (by simp)

theorem kernel_hasDerivWithinAt_right {H U : ℝ → ℂ} (W : ℂ)
    {y : ℝ} {dU : ℂ} (hU : HasDerivAt U dU y) :
    HasDerivWithinAt (fun x => kernel H U W x y)
      (H y * dU / W) (Ici y) y := by
  exact ((hU.const_mul (H y)).div_const W).hasDerivWithinAt.congr_of_mem
    (fun z hz => kernel_of_ge H U W hz) (by simp)

theorem kernel_derivWithin_left {H U : ℝ → ℂ} (W : ℂ)
    {y : ℝ} {dH : ℂ} (hH : HasDerivAt H dH y) :
    derivWithin (fun x => kernel H U W x y) (Iic y) y = dH * U y / W :=
  (kernel_hasDerivWithinAt_left W hH).derivWithin (uniqueDiffOn_Iic y y (by simp))

theorem kernel_derivWithin_right {H U : ℝ → ℂ} (W : ℂ)
    {y : ℝ} {dU : ℂ} (hU : HasDerivAt U dU y) :
    derivWithin (fun x => kernel H U W x y) (Ici y) y = H y * dU / W :=
  (kernel_hasDerivWithinAt_right W hU).derivWithin (uniqueDiffOn_Ici y y (by simp))

theorem kernel_hasDerivAt_of_lt {H U : ℝ → ℂ} (W : ℂ)
    {x y : ℝ} {dH : ℂ} (hxy : x < y) (hH : HasDerivAt H dH x) :
    HasDerivAt (fun z => kernel H U W z y) (dH * U y / W) x := by
  apply ((hH.mul_const (U y)).div_const W).congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds hxy] with z hz
  exact kernel_of_le H U W hz.le

theorem kernel_hasDerivAt_of_gt {H U : ℝ → ℂ} (W : ℂ)
    {x y : ℝ} {dU : ℂ} (hxy : y < x) (hU : HasDerivAt U dU x) :
    HasDerivAt (fun z => kernel H U W z y) (H y * dU / W) x := by
  apply ((hU.const_mul (H y)).div_const W).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hxy] with z hz
  exact kernel_of_ge H U W hz.le

/-- Classical C² solution of u'' = A(x)u; no boundary or kernel assertion. -/
structure ClassicalSolution (A : ℝ → ℂ) where
  value : ℝ → ℂ
  regularity : ContDiff ℝ 2 value
  equation : ∀ x, deriv (deriv value) x = A x * value x

namespace ClassicalSolution
variable {A : ℝ → ℂ}

theorem hasDeriv_value (H : ClassicalSolution A) (x : ℝ) :
    HasDerivAt H.value (deriv H.value x) x :=
  (H.regularity.differentiable (by norm_num) x).hasDerivAt

theorem hasDeriv_first (H : ClassicalSolution A) (x : ℝ) :
    HasDerivAt (deriv H.value) (A x * H.value x) x := by
  have h1 : ContDiff ℝ 1 (deriv H.value) :=
    (contDiff_succ_iff_deriv.mp H.regularity).2.2
  simpa only [H.equation x] using
    (h1.differentiable (by norm_num) x).hasDerivAt

theorem continuous_first (H : ClassicalSolution A) :
    Continuous (deriv H.value) := by
  have h1 : ContDiff ℝ 1 (deriv H.value) :=
    (contDiff_succ_iff_deriv.mp H.regularity).2.2
  exact h1.continuous

end ClassicalSolution

variable {A : ℝ → ℂ}

noncomputable def wronskianAt (H U : ClassicalSolution A) (x : ℝ) : ℂ :=
  RWZ.wronskian (H.value x) (deriv H.value x) (U.value x) (deriv U.value x)

noncomputable def denominator (H U : ClassicalSolution A) : ℂ :=
  wronskianAt H U 0

theorem hasDeriv_wronskian (H U : ClassicalSolution A) (x : ℝ) :
    HasDerivAt (wronskianAt H U) 0 x := by
  have hd := ((H.hasDeriv_value x).mul (U.hasDeriv_first x)).sub
    ((U.hasDeriv_value x).mul (H.hasDeriv_first x))
  change HasDerivAt
    (fun z => H.value z * deriv U.value z - U.value z * deriv H.value z) 0 x
  convert hd using 1
  ring

theorem wronskianAt_eq_denominator (H U : ClassicalSolution A) (x : ℝ) :
    wronskianAt H U x = denominator H U :=
  is_const_of_deriv_eq_zero (fun z => (hasDeriv_wronskian H U z).differentiableAt)
    (fun z => (hasDeriv_wronskian H U z).deriv) x 0

/-- The constructed kernel. Nonzero W is required for its unit-jump theorem. -/
noncomputable def radialKernel (H U : ClassicalSolution A) (x y : ℝ) : ℂ :=
  kernel H.value U.value (denominator H U) x y

theorem radialKernel_continuous (H U : ClassicalSolution A) :
    Continuous (fun p : ℝ × ℝ => radialKernel H U p.1 p.2) :=
  kernel_continuous H.regularity.continuous U.regularity.continuous _

theorem radialKernel_continuousAt_diagonal (H U : ClassicalSolution A) (y : ℝ) :
    ContinuousAt (fun x => radialKernel H U x y) y :=
  ((radialKernel_continuous H U).comp (continuous_id.prodMk continuous_const)).continuousAt

theorem radialKernel_reciprocity (H U : ClassicalSolution A) (x y : ℝ) :
    radialKernel H U x y = radialKernel H U y x :=
  kernel_reciprocity H.value U.value _ x y

/-- Actual one-sided derivatives of the constructed quotient have jump +1. -/
theorem radialKernel_derivative_jump (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) (y : ℝ) :
    derivWithin (fun x => radialKernel H U x y) (Ici y) y -
      derivWithin (fun x => radialKernel H U x y) (Iic y) y = 1 := by
  change derivWithin (fun x => kernel H.value U.value (denominator H U) x y) _ _ -
    derivWithin (fun x => kernel H.value U.value (denominator H U) x y) _ _ = 1
  rw [kernel_derivWithin_right _ (U.hasDeriv_value y),
    kernel_derivWithin_left _ (H.hasDeriv_value y)]
  calc
    _ = wronskianAt H U y / denominator H U := by
      dsimp [wronskianAt, RWZ.wronskian]
      ring
    _ = 1 := by rw [wronskianAt_eq_denominator]; exact div_self hW

theorem radialKernel_hasDerivAt_of_lt (H U : ClassicalSolution A)
    {x y : ℝ} (hxy : x < y) :
    HasDerivAt (fun z => radialKernel H U z y)
      (deriv H.value x * U.value y / denominator H U) x :=
  kernel_hasDerivAt_of_lt _ hxy (H.hasDeriv_value x)

theorem radialKernel_hasDerivAt_of_gt (H U : ClassicalSolution A)
    {x y : ℝ} (hxy : y < x) :
    HasDerivAt (fun z => radialKernel H U z y)
      (H.value y * deriv U.value x / denominator H U) x :=
  kernel_hasDerivAt_of_gt _ hxy (U.hasDeriv_value x)

/-- The left-hand limit of the classical first derivative, not an assumed trace. -/
theorem radialKernel_deriv_tendsto_left (H U : ClassicalSolution A) (y : ℝ) :
    Tendsto (deriv (fun x => radialKernel H U x y)) (𝓝[<] y)
      (𝓝 (deriv H.value y * U.value y / denominator H U)) := by
  have h : Tendsto (fun x => deriv H.value x * U.value y / denominator H U)
      (𝓝[<] y) (𝓝 (deriv H.value y * U.value y / denominator H U)) :=
    ((H.continuous_first.continuousAt.mul_const (U.value y)).div_const
      (denominator H U)).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (radialKernel_hasDerivAt_of_lt H U hx).deriv.symm

/-- The right-hand limit of the classical first derivative. -/
theorem radialKernel_deriv_tendsto_right (H U : ClassicalSolution A) (y : ℝ) :
    Tendsto (deriv (fun x => radialKernel H U x y)) (𝓝[>] y)
      (𝓝 (H.value y * deriv U.value y / denominator H U)) := by
  have h : Tendsto (fun x => H.value y * deriv U.value x / denominator H U)
      (𝓝[>] y) (𝓝 (H.value y * deriv U.value y / denominator H U)) :=
    ((U.continuous_first.continuousAt.const_mul (H.value y)).div_const
      (denominator H U)).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (radialKernel_hasDerivAt_of_gt H U hx).deriv.symm

theorem radialKernel_hasDerivAt_first_of_lt (H U : ClassicalSolution A)
    {x y : ℝ} (hxy : x < y) :
    HasDerivAt (deriv (fun z => radialKernel H U z y))
      (A x * radialKernel H U x y) x := by
  have he : (deriv (fun z => radialKernel H U z y)) =ᶠ[𝓝 x]
      (fun z => deriv H.value z * U.value y / denominator H U) := by
    filter_upwards [isOpen_Iio.mem_nhds hxy] with z hz
    exact (radialKernel_hasDerivAt_of_lt H U hz).deriv
  have hd := (((H.hasDeriv_first x).mul_const (U.value y)).div_const
    (denominator H U)).congr_of_eventuallyEq he
  convert hd using 1
  rw [radialKernel, kernel_of_le _ _ _ hxy.le]
  ring

theorem radialKernel_hasDerivAt_first_of_gt (H U : ClassicalSolution A)
    {x y : ℝ} (hxy : y < x) :
    HasDerivAt (deriv (fun z => radialKernel H U z y))
      (A x * radialKernel H U x y) x := by
  have he : (deriv (fun z => radialKernel H U z y)) =ᶠ[𝓝 x]
      (fun z => H.value y * deriv U.value z / denominator H U) := by
    filter_upwards [isOpen_Ioi.mem_nhds hxy] with z hz
    exact (radialKernel_hasDerivAt_of_gt H U hz).deriv
  have hd := (((U.hasDeriv_first x).const_mul (H.value y)).div_const
    (denominator H U)).congr_of_eventuallyEq he
  convert hd using 1
  rw [radialKernel, kernel_of_ge _ _ _ hxy.le]
  ring

/-- Exact homogeneous radial equation at every point off the source. -/
theorem radialKernel_ode (H U : ClassicalSolution A) {x y : ℝ} (hxy : x ≠ y) :
    deriv (deriv (fun z => radialKernel H U z y)) x = A x * radialKernel H U x y := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (radialKernel_hasDerivAt_first_of_lt H U h).deriv
  · exact (radialKernel_hasDerivAt_first_of_gt H U h).deriv

/-- The frequency-domain operator has the paper's +delta convention. -/
theorem radialKernel_frequency_ode (k : ℂ) (Q : ℝ → ℂ)
    (H U : ClassicalSolution (fun x => Q x - k ^ 2))
    {x y : ℝ} (hxy : x ≠ y) :
    deriv (deriv (fun z => radialKernel H U z y)) x +
      (k ^ 2 - Q x) * radialKernel H U x y = 0 := by
  rw [radialKernel_ode H U hxy]
  ring

theorem kernel_tendsto_atBot {H U : ℝ → ℂ} (W : ℂ) (y : ℝ) {L : ℂ}
    (hH : Tendsto H atBot (𝓝 L)) :
    Tendsto (fun x => kernel H U W x y) atBot (𝓝 (L * U y / W)) := by
  apply ((hH.mul_const (U y)).div_const W).congr'
  filter_upwards [eventually_le_atBot y] with x hx
  exact (kernel_of_le H U W hx).symm

theorem kernel_tendsto_atTop {H U : ℝ → ℂ} (W : ℂ) (y : ℝ) {L : ℂ}
    (hU : Tendsto U atTop (𝓝 L)) :
    Tendsto (fun x => kernel H U W x y) atTop (𝓝 (H y * L / W)) := by
  apply ((hU.const_mul (H y)).div_const W).congr'
  filter_upwards [eventually_ge_atTop y] with x hx
  exact (kernel_of_ge H U W hx).symm

/-- A boundary condition on H itself propagates to the constructed kernel. -/
theorem radialKernel_decay_atBot (H U : ClassicalSolution A) (y : ℝ)
    (hH : Tendsto H.value atBot (𝓝 0)) :
    Tendsto (fun x => radialKernel H U x y) atBot (𝓝 0) := by
  simpa only [zero_mul, zero_div] using kernel_tendsto_atBot (denominator H U) y hH

/-- A boundary condition on U itself propagates to the constructed kernel. -/
theorem radialKernel_decay_atTop (H U : ClassicalSolution A) (y : ℝ)
    (hU : Tendsto U.value atTop (𝓝 0)) :
    Tendsto (fun x => radialKernel H U x y) atTop (𝓝 0) := by
  simpa only [mul_zero, zero_div] using kernel_tendsto_atTop (denominator H U) y hU

/-- Unit normalization of H transfers with its exact fixed-source coefficient. -/
theorem radialKernel_normalized_atBot (H U : ClassicalSolution A)
    (y : ℝ) (weight : ℝ → ℂ)
    (hH : Tendsto (fun x => H.value x * weight x) atBot (𝓝 1)) :
    Tendsto (fun x => radialKernel H U x y * weight x) atBot
      (𝓝 (U.value y / denominator H U)) := by
  have h := hH.mul_const (U.value y / denominator H U)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_le_atBot y] with x hx
  rw [radialKernel, kernel_of_le _ _ _ hx]
  ring

/-- Unit normalization of U transfers with its exact fixed-source coefficient. -/
theorem radialKernel_normalized_atTop (H U : ClassicalSolution A)
    (y : ℝ) (weight : ℝ → ℂ)
    (hU : Tendsto (fun x => U.value x * weight x) atTop (𝓝 1)) :
    Tendsto (fun x => radialKernel H U x y * weight x) atTop
      (𝓝 (H.value y / denominator H U)) := by
  have h := hU.mul_const (H.value y / denominator H U)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop y] with x hx
  rw [radialKernel, kernel_of_ge _ _ _ hx]
  ring

/-- The wrong denominator sign reverses the actual one-sided jump. -/
theorem reversed_denominator_derivative_jump (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) (y : ℝ) :
    derivWithin (fun x => kernel H.value U.value (-denominator H U) x y) (Ici y) y -
      derivWithin (fun x => kernel H.value U.value (-denominator H U) x y) (Iic y) y =
        -1 := by
  rw [kernel_derivWithin_right _ (U.hasDeriv_value y),
    kernel_derivWithin_left _ (H.hasDeriv_value y)]
  calc
    _ = wronskianAt H U y / (-denominator H U) := by
      dsimp [wronskianAt, RWZ.wronskian]
      ring
    _ = -1 := by rw [wronskianAt_eq_denominator]; simp [hW]

theorem reversed_denominator_not_unit_jump (H U : ClassicalSolution A)
    (hW : denominator H U ≠ 0) (y : ℝ) :
    derivWithin (fun x => kernel H.value U.value (-denominator H U) x y) (Ici y) y -
      derivWithin (fun x => kernel H.value U.value (-denominator H U) x y) (Iic y) y ≠
        1 := by
  rw [reversed_denominator_derivative_jump H U hW]
  norm_num

end RWZ.GreenKernel
