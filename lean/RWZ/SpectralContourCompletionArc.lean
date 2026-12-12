import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

/-- The literal pole tangent-density identity. There is one factor i
from the angle tangent; the s-to-k Jacobian belongs in B separately. -/
theorem circle_pole_density (B : ℂ→ℂ) (a : ℂ) {r : ℝ} (hr : r≠0) (θ : ℝ) :
    deriv (circleMap a r) θ • (B (circleMap a r θ)/(circleMap a r θ-a))=
      I*B (circleMap a r θ) := by
  rw [deriv_circleMap,smul_eq_mul,circleMap_sub_center a r θ]
  have hn : circleMap 0 r θ≠0 := by simpa only [circleMap_sub_center] using
    (sub_ne_zero.mpr (circleMap_ne_center (c:=a) (θ:=θ) hr))
  calc
    _ = I*(circleMap 0 r θ*(B (circleMap a r θ)/circleMap 0 r θ)) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ hn]

/-- A local analytic numerator supplies genuine finite-angle
integrability and its small-radius integral limit. The physical AS
consumer derives B and its actual lateral overlap independently. -/
theorem analytic_arc_numerator_limit {B : ℂ→ℂ} {a : ℂ}
    (hB : AnalyticAt ℂ B a) (u v : ℝ) :
    (∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      IntervalIntegrable (fun θ => I*B (circleMap a r θ)) volume u v) ∧
    Tendsto (fun r : ℝ => ∫ θ in u..v,I*B (circleMap a r θ)) (𝓝[>] 0)
      (𝓝 (((v-u:ℝ):ℂ)*(I*B a))) := by
  obtain ⟨δ,hδ,hBa⟩ := hB.exists_ball_analyticOnNhd
  have he : ∀ᶠ z in 𝓝 a,‖B z‖<‖B a‖+1 :=
    hB.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by linarith : ‖B a‖<‖B a‖+1))
  obtain ⟨d,hd,hBd⟩ := Metric.mem_nhds_iff.mp he
  let R := min δ d
  have hR : 0<R := lt_min hδ hd
  have hcont {r : ℝ} (hr : 0<r) (hrr : r<R) :
      Continuous (fun θ => I*B (circleMap a r θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hb : circleMap a r θ∈ball a δ := by
      rw [mem_ball,dist_eq_norm,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr]
      exact hrr.trans_le (min_le_left _ _)
    exact continuousAt_const.mul ((hBa _ hb).continuousAt.comp (continuous_circleMap a r).continuousAt)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,0<r ∧ r<R := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr hrr
    exact ⟨hr,hrr⟩
  have hint : ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntervalIntegrable (fun θ => I*B (circleMap a r θ)) volume u v :=
    hsmall.mono (fun _ hr => (hcont hr.1 hr.2).intervalIntegrable u v)
  have hmeas : ∀ᶠ r : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun θ => I*B (circleMap a r θ)) (volume.restrict (Ι u v)) :=
    hint.mono (fun _ h => h.def'.aestronglyMeasurable)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0,∀ᵐ θ : ℝ, θ∈Ι u v →
      ‖I*B (circleMap a r θ)‖≤‖B a‖+1 := by
    filter_upwards [hsmall] with r hr
    exact Eventually.of_forall (fun θ _ => by
      rw [norm_mul,norm_I,one_mul]
      have hb : circleMap a r θ∈ball a d := by
        rw [mem_ball,dist_eq_norm,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr.1]
        exact hr.2.trans_le (min_le_right _ _)
      exact (hBd hb).le)
  have hpoint : ∀ θ : ℝ,Tendsto (fun r : ℝ => I*B (circleMap a r θ)) (𝓝[>] 0) (𝓝 (I*B a)) := by
    intro θ
    have hc : ContinuousAt (fun r : ℝ => circleMap a r θ) 0 := by unfold circleMap;fun_prop
    have hto : Tendsto (fun r : ℝ => circleMap a r θ) (𝓝[>] 0) (𝓝 a) := by
      simpa only [circleMap_zero_radius,Function.const_apply] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds (x:=I)).mul (hB.continuousAt.tendsto.comp hto)
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => ‖B a‖+1) hmeas hbound (intervalIntegrable_const) (Eventually.of_forall (fun θ _ => hpoint θ))
  refine ⟨⟨R,hR,fun r hr hrr => (hcont hr hrr).intervalIntegrable u v⟩,?_⟩
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hlim

end RWZ.SpectralContourCompletion
