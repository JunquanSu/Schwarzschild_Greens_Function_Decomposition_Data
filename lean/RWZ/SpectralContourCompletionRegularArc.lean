import RWZ.SpectralContourCompletionArc

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

/-- A proved analytic extension gives actual small-circle integrals,
not analyticity of an arbitrary assigned value at the deleted center. -/
theorem regular_circle_from_extension {f G : ℂ→ℂ} {a : ℂ}
    (hG : AnalyticAt ℂ G a) (heq : f=ᶠ[𝓝[≠] a] G) :
    ∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      CircleIntegrable f a r ∧ (∮ z in C(a,r),f z)=0 := by
  obtain ⟨d,hd,ha⟩ := hG.exists_ball_analyticOnNhd
  obtain ⟨e,he,hmatch⟩ := Metric.mem_nhdsWithin_iff.mp heq
  refine ⟨min d e,lt_min hd he,fun r hr hrr => ?_⟩
  have hga : AnalyticOnNhd ℂ G (closedBall a r) :=
    fun z hz => ha z (closedBall_subset_ball (hrr.trans_le (min_le_left _ _)) hz)
  have he (z : ℂ) (hz : z∈sphere a r) : f z=G z := by
    apply hmatch
    refine ⟨sphere_subset_ball (hrr.trans_le (min_le_right _ _)) hz,?_⟩
    intro hn
    subst z
    simp only [mem_sphere,dist_self] at hz
    linarith
  have hc : ContinuousOn f (sphere a r) :=
    (hga.continuousOn.mono sphere_subset_closedBall).congr (fun z hz => he z hz)
  refine ⟨hc.circleIntegrable hr.le,?_⟩
  rw [circleIntegral.integral_congr hr.le he]
  apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le (s:=∅)
    Set.countable_empty hga.continuousOn
  intro z hz
  exact (hga z (ball_subset_closedBall hz.1)).differentiableAt

/-- The same actual extension gives vanishing individual finite-angle
arcs. This result will be consumed at every physical non-AS lattice point. -/
theorem regular_arc_from_extension {f G : ℂ→ℂ} {a : ℂ}
    (hG : AnalyticAt ℂ G a) (heq : f=ᶠ[𝓝[≠] a] G) (u v : ℝ) :
    (∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      IntervalIntegrable (fun θ => deriv (circleMap a r) θ • f (circleMap a r θ)) volume u v) ∧
    Tendsto (fun r : ℝ => ∫ θ in u..v,deriv (circleMap a r) θ • f (circleMap a r θ))
      (𝓝[>] 0) (𝓝 0) := by
  let B : ℂ→ℂ := fun z => (z-a)*G z
  have hB : AnalyticAt ℂ B a := (analyticAt_id.sub analyticAt_const).mul hG
  obtain ⟨⟨d,hd,hint⟩,hlim⟩ := analytic_arc_numerator_limit hB u v
  obtain ⟨e,he,hmatch⟩ := Metric.mem_nhdsWithin_iff.mp heq
  let R := min d e
  have hR : 0<R := lt_min hd he
  have hdensity {r : ℝ} (hr : 0<r) (hrr : r<R) :
      (fun θ => deriv (circleMap a r) θ • f (circleMap a r θ))=
        (fun θ => I*B (circleMap a r θ)) := by
    funext θ
    have hn := circleMap_ne_center (c:=a) (θ:=θ) hr.ne'
    have hf : f (circleMap a r θ)=G (circleMap a r θ) := by
      apply hmatch
      exact ⟨sphere_subset_ball (hrr.trans_le (min_le_right _ _)) (circleMap_mem_sphere a hr.le θ),hn⟩
    have hquot : G (circleMap a r θ)=B (circleMap a r θ)/(circleMap a r θ-a) := by
      dsimp [B]
      rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
    rw [hf,hquot]
    exact circle_pole_density _ _ hr.ne' θ
  refine ⟨⟨R,hR,fun r hr hrr => ?_⟩,?_⟩
  · rw [hdensity hr hrr]
    exact hint r hr (hrr.trans_le (min_le_left _ _))
  · have hz : (((v-u:ℝ):ℂ)*(I*B a))=0 := by simp [B]
    rw [hz] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr hrr
    rw [hdensity hr hrr]

end RWZ.SpectralContourCompletion
