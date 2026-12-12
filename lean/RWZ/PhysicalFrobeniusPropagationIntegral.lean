import RWZ.PhysicalFrobeniusPropagationFlow
import RWZ.ComplexHorizonHolomorphy

namespace RWZ
open Set MeasureTheory Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem propagation_parameter_deriv_measurable {F : ℂ → ℝ → E} {w : ℂ}
    (hm : ∀ z, AEStronglyMeasurable (F z))
    (hd : ∀ u, DifferentiableAt ℂ (fun z => F z u) w) :
    AEStronglyMeasurable (fun u => deriv (fun z => F z u) w) := by
  let h : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := by
    simpa only [h,one_div,add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have htC : Tendsto (fun n => (h n:ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ht.ofReal,Eventually.of_forall (fun n => by simpa using (ne_of_gt (hp n)))⟩
  let G : ℕ → ℝ → E := fun n u => (h n:ℂ)⁻¹ • (F (w+(h n:ℂ)) u-F w u)
  have hG (n : ℕ) : AEStronglyMeasurable (G n) := ((hm _).sub (hm _)).const_smul _
  apply aestronglyMeasurable_of_tendsto_ae atTop hG
  apply Eventually.of_forall
  intro u
  simpa only [G] using (hd u).hasDerivAt.tendsto_slope_zero.comp htC

/-- Banach-valued holomorphic integral, with its derivative majorant proved
by Cauchy on a buffered disk, and derivative measurability from actual slopes. -/
theorem propagation_integral_differentiable {F : ℂ → ℝ → E} {B : ℝ → ℝ}
    {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ z, AEStronglyMeasurable (F z))
    (hd : ∀ u, Differentiable ℂ (fun z => F z u))
    (hB : Integrable B) (hb : ∀ z ∈ closedBall w (2*r), ∀ u, ‖F z u‖ ≤ B u) :
    DifferentiableAt ℂ (fun z => ∫ u, F z u) w := by
  have hi : Integrable (F w) := hB.mono' (hm w)
    (Eventually.of_forall (hb w (mem_closedBall_self (by positivity))))
  have hder (u : ℝ) (z : ℂ) (_hz : z ∈ ball w r) :
      HasDerivAt (fun v => F v u) (deriv (fun v => F v u) z) z := (hd u z).hasDerivAt
  have hbound (u : ℝ) (z : ℂ) (hz : z ∈ ball w r) : ‖deriv (fun v => F v u) z‖ ≤ B u/r := by
    rw [←Complex.cderiv_eq_deriv isOpen_univ (hd u).differentiableOn hr (subset_univ _)]
    apply Complex.norm_cderiv_le hr
    intro v hv
    apply hb v
    rw [mem_closedBall,dist_eq_norm]
    have hvz : dist v z = r := mem_sphere.mp hv
    have hzw : dist z w < r := mem_ball.mp hz
    calc
      ‖v-w‖ = dist v w := rfl
      _ ≤ dist v z+dist z w := dist_triangle _ _ _
      _ ≤ 2*r := by linarith
  have hdm := propagation_parameter_deriv_measurable hm (fun u => hd u w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hr (Eventually.of_forall hm) hi hdm
    (Eventually.of_forall hbound) (hB.div_const r) (Eventually.of_forall hder)).2.differentiableAt

end RWZ
