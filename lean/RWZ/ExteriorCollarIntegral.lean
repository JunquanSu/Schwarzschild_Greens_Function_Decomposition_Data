import RWZ.ExteriorCollarDescent
import RWZ.PhysicalFrobeniusPropagationIntegral

namespace RWZ.ExteriorCollar
open Set MeasureTheory Filter Metric Complex
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem local_parameter_deriv_measurable {F : ℂ → ℝ → E} {w : ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hw : w ∈ U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableAt ℂ (fun z => F z u) w) :
    AEStronglyMeasurable (fun u => deriv (fun z => F z u) w) := by
  classical
  let G : ℂ → ℝ → E := fun z u => if z ∈ U then F z u else 0
  have hG (z : ℂ) : AEStronglyMeasurable (G z) := by
    by_cases hz : z ∈ U
    · simpa [G,hz] using hm z hz
    · simpa [G,hz] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0:E)))
  have he (u : ℝ) : (fun z => G z u) =ᶠ[𝓝 w] (fun z => F z u) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    simp [G,hz]
  have hdm := propagation_parameter_deriv_measurable hG
    (fun u => ((hd u).hasDerivAt.congr_of_eventuallyEq (he u)).differentiableAt)
  have heq : (fun u => deriv (fun z => G z u) w) = (fun u => deriv (fun z => F z u) w) :=
    funext (fun u => (he u).deriv_eq)
  rwa [heq] at hdm

/-- Local Banach-valued version of the existing propagation integral
theorem. The actual derivative majorant is obtained by Cauchy and
measurability from difference quotients. -/
theorem local_integral_differentiable {F : ℂ → ℝ → E} {B : ℝ → ℝ}
    {w : ℂ} {r : ℝ} {U : Set ℂ} (hU : IsOpen U) (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableOn ℂ (fun z => F z u) U)
    (hB : Integrable B) (hb : ∀ z ∈ closedBall w (2*r), ∀ u, ‖F z u‖ ≤ B u) :
    DifferentiableAt ℂ (fun z => ∫ u, F z u) w := by
  have hw : w ∈ U := hball (mem_closedBall_self (by positivity))
  have hi : Integrable (F w) := hB.mono' (hm w hw)
    (Eventually.of_forall (hb w (mem_closedBall_self (by positivity))))
  have hder (u : ℝ) (z : ℂ) (hz : z ∈ ball w r) :
      HasDerivAt (fun v => F v u) (deriv (fun v => F v u) z) z :=
    ((hd u).differentiableAt (hU.mem_nhds
      (hball ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hz)))).hasDerivAt
  have hbound (u : ℝ) (z : ℂ) (hz : z ∈ ball w r) : ‖deriv (fun v => F v u) z‖ ≤ B u/r := by
    have hsub : closedBall z r ⊆ U := by
      intro v hv
      apply hball
      rw [mem_closedBall] at hv ⊢
      have hh := dist_triangle v z w
      have hzw := mem_ball.mp hz
      linarith
    rw [←Complex.cderiv_eq_deriv hU (hd u) hr hsub]
    apply Complex.norm_cderiv_le hr
    intro v hv
    apply hb v
    rw [mem_closedBall]
    have hdist := dist_triangle v z w
    have hvz := mem_sphere.mp hv
    have hzw := mem_ball.mp hz
    linarith
  have hdm := local_parameter_deriv_measurable hU hw hm
    (fun u => (hd u).differentiableAt (hU.mem_nhds hw))
  have hmeas : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact hm z hz
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr
    hmeas hi hdm
    (Eventually.of_forall hbound) (hB.div_const r) (Eventually.of_forall hder)).2.differentiableAt

end RWZ.ExteriorCollar
