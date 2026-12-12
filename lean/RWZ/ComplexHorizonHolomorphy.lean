import RWZ.ComplexHorizonFamily
import RWZ.CauchyRemainder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace RWZ
open Set MeasureTheory Filter Metric
open scoped Topology

def complexHorizonHalfPlane : Set ℂ := {z | 0 < z.re}
def complexHorizonDomain (V : ℝ → ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ potentialMass V < ‖z‖}

theorem complex_horizon_halfplane_open : IsOpen complexHorizonHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem complex_horizon_domain_open (V : ℝ → ℝ) : IsOpen (complexHorizonDomain V) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const continuous_norm)

/-- Derivative measurability is obtained from ACTUAL measurable difference
quotients; it is not an extra assumption about the unknown integral. -/
theorem complex_horizon_parameter_deriv_measurable {F : ℂ → ℝ → ℂ} {w : ℂ}
    (hm : ∀ z, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableAt ℂ (fun z => F z u) w) :
    AEStronglyMeasurable (fun u => deriv (fun z => F z u) w) := by
  let h : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := by
    simpa only [h,one_div,add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have htC : Tendsto (fun n => (h n:ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨ht.ofReal, Eventually.of_forall (fun n => ?_)⟩
    simpa using (ne_of_gt (hp n))
  let G : ℕ → ℝ → ℂ := fun n u => (h n:ℂ)⁻¹*(F (w+(h n:ℂ)) u-F w u)
  have hG (n : ℕ) : AEStronglyMeasurable (G n) := by
    exact ((hm _).sub (hm _)).const_mul _
  apply aestronglyMeasurable_of_tendsto_ae atTop hG
  apply Eventually.of_forall
  intro u
  simpa only [G,smul_eq_mul] using ((hd u).hasDerivAt.tendsto_slope_zero.comp htC)

theorem complex_horizon_parameter_deriv_measurable_on {F : ℂ → ℝ → ℂ} {w : ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hw : w ∈ U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableAt ℂ (fun z => F z u) w) :
    AEStronglyMeasurable (fun u => deriv (fun z => F z u) w) := by
  classical
  let G : ℂ → ℝ → ℂ := fun z u => if z ∈ U then F z u else 0
  have hG (z : ℂ) : AEStronglyMeasurable (G z) := by
    by_cases hz : z ∈ U
    · simpa [G,hz] using hm z hz
    · simpa [G,hz] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0:ℂ)))
  have he (u : ℝ) : (fun z => G z u) =ᶠ[𝓝 w] (fun z => F z u) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    simp [G,hz]
  have hdm := complex_horizon_parameter_deriv_measurable hG
    (fun u => ((hd u).hasDerivAt.congr_of_eventuallyEq (he u)).differentiableAt)
  have heq : (fun u => deriv (fun z => G z u) w) = (fun u => deriv (fun z => F z u) w) :=
    funext (fun u => (he u).deriv_eq)
  rwa [heq] at hdm

/-- A locally dominated holomorphic integral, with the derivative bound
derived by Cauchy on a buffered disk and its measurability proved above. -/
theorem complex_horizon_integral_differentiable {F : ℂ → ℝ → ℂ} {B : ℝ → ℝ}
    {w : ℂ} {r : ℝ} {U : Set ℂ} (hU : IsOpen U) (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableOn ℂ (fun z => F z u) U)
    (hB : Integrable B) (hb : ∀ z ∈ closedBall w (2*r), ∀ u, ‖F z u‖ ≤ B u) :
    DifferentiableAt ℂ (fun z => ∫ u, F z u) w := by
  have hw : w ∈ U := hball (mem_closedBall_self (by positivity))
  have hi : Integrable (F w) := hB.mono' (hm w hw)
    (Eventually.of_forall (hb w (mem_closedBall_self (by positivity))))
  let F' : ℂ → ℝ → ℂ := fun z u => deriv (fun v => F v u) z
  have hder (u : ℝ) (z : ℂ) (hz : z ∈ ball w r) : HasDerivAt (fun v => F v u) (F' z u) z := by
    exact ((hd u).differentiableAt (hU.mem_nhds
      (hball ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hz)))).hasDerivAt
  have hbound (u : ℝ) (z : ℂ) (hz : z ∈ ball w r) : ‖F' z u‖ ≤ B u/r := by
    exact doubled_disk_derivative_bound hr (ball_subset_closedBall hz)
      ((hd u).diffContOnCl_ball hball) (fun v hv => hb v hv u)
  have hmeas : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact hm z hz
  have hdm := complex_horizon_parameter_deriv_measurable_on hU hw hm
    (fun u => (hd u).differentiableAt (hU.mem_nhds hw))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr hmeas hi hdm
    (Eventually.of_forall hbound) (hB.div_const r) (Eventually.of_forall hder)).2.differentiableAt

theorem complex_horizon_kernel_parameter_differentiable (X u : ℝ) :
    DifferentiableOn ℂ (fun z => complexHorizonKernel z X u) complexHorizonHalfPlane := by
  intro z hz
  have hz0 : z ≠ 0 := by intro he; simp [complexHorizonHalfPlane,he] at hz
  have hn : (2:ℂ)*z ≠ 0 := mul_ne_zero (by norm_num) hz0
  apply DifferentiableAt.differentiableWithinAt
  unfold complexHorizonKernel
  apply DifferentiableAt.div
  · fun_prop
  · fun_prop
  · exact hn
end RWZ
