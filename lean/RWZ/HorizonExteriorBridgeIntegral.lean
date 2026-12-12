import RWZ.PhysicalFrobeniusPropagationIntegral

/-! Local-domain Banach-valued holomorphic integration. The derivative
majorant follows from the actual buffered complex ball, including all rows. -/
namespace RWZ
open Set Filter Metric MeasureTheory
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem horizon_exterior_bridge_integral_analytic {F : ℂ → ℝ → E} {B : ℝ → ℝ}
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ} {r : ℝ} (hr : 0<r)
    (hball : closedBall w (2*r)⊆U)
    (hm : ∀ z∈U, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableOn ℂ (fun z => F z u) U)
    (hB : Integrable B) (hb : ∀ z∈closedBall w (2*r), ∀ u, ‖F z u‖≤B u) :
    DifferentiableAt ℂ (fun z => ∫ u, F z u) w := by
  have hw : w∈U := hball (mem_closedBall_self (by positivity))
  have hi : Integrable (F w) := hB.mono' (hm w hw)
    (Eventually.of_forall (hb w (mem_closedBall_self (by positivity))))
  have hinner {z : ℂ} (hz : z∈ball w r) : closedBall z r⊆closedBall w (2*r) := by
    intro v hv
    have hh := dist_triangle v z w
    have hv' := mem_closedBall.mp hv
    have hz' := mem_ball.mp hz
    exact mem_closedBall.mpr (by linarith)
  have hder (u : ℝ) (z : ℂ) (hz : z∈ball w r) :
      HasDerivAt (fun v => F v u) (deriv (fun v => F v u) z) z :=
    ((hd u).differentiableAt (hU.mem_nhds (hball
      (hinner hz (mem_closedBall_self hr.le))))).hasDerivAt
  have hbound (u : ℝ) (z : ℂ) (hz : z∈ball w r) :
      ‖deriv (fun v => F v u) z‖≤B u/r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hd u).diffContOnCl_ball ((hinner hz).trans hball))
    intro v hv
    exact hb v (hinner hz (sphere_subset_closedBall hv)) u
  classical
  let G : ℂ → ℝ → E := fun z u => if z∈U then F z u else 0
  have hG (z : ℂ) : AEStronglyMeasurable (G z) := by
    by_cases hz : z∈U
    · simpa [G,hz] using hm z hz
    · simpa [G,hz] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0:E)))
  have he (u : ℝ) : (fun z => G z u)=ᶠ[𝓝 w] (fun z => F z u) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    simp [G,hz]
  have hdm0 := propagation_parameter_deriv_measurable hG
    (fun u => ((hd u).differentiableAt (hU.mem_nhds hw)).congr_of_eventuallyEq (he u))
  have hdm : AEStronglyMeasurable (fun u => deriv (fun z => F z u) w) := by
    convert hdm0 using 1
    funext u
    exact (he u).deriv_eq.symm
  have hmeas : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact hm z hz
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr hmeas hi hdm
    (Eventually.of_forall hbound) (hB.div_const r) (Eventually.of_forall hder)).2.differentiableAt

end RWZ
