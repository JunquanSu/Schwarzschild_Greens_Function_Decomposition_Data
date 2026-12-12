import RWZ.ASFrequencyIndentationGeometry

namespace RWZ.ASFrequencyIndentation
open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def regularDensity (A : ℂ→ℂ) (a : ℂ) (σ r θ : ℝ) : ℂ :=
  -((σ:ℂ)*Complex.I)*A (point a σ r θ)

noncomputable def regularIntegral (A : ℂ→ℂ) (a : ℂ) (σ r : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..Real.pi,regularDensity A a σ r θ

theorem regular_continuous {A : ℂ→ℂ} {a : ℂ} (hA : AnalyticAt ℂ A a) (σ : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,Continuous (regularDensity A a σ r) := by
  obtain ⟨R,hR,hball⟩ := hA.exists_ball_analyticOnNhd
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hR)] with r hr hrR
  have hr0 : 0<r := hr
  have hc : Continuous (fun θ : ℝ => A (point a σ r θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hp : point a σ r θ ∈ Metric.ball a R := by
      rw [Metric.mem_ball,point_distance,abs_of_pos hr0]
      exact hrR
    exact ContinuousAt.comp (f:=point a σ r)
      (hball _ hp).continuousAt (point_hasDerivAt a σ r θ).continuousAt
  exact continuous_const.mul hc

/-- Analytic numerator gives a genuine uniform angular domination on
shrinking circles, not a fixed-angle asymptotic shortcut. -/
theorem regular_limit {A : ℂ→ℂ} {a : ℂ} (hA : AnalyticAt ℂ A a) (σ : ℝ) :
    Tendsto (regularIntegral A a σ) (𝓝[>] 0)
      (𝓝 ((Real.pi:ℂ)*(-((σ:ℂ)*Complex.I))*A a)) := by
  let γ : ℂ := -((σ:ℂ)*Complex.I)
  have hnorm : ∀ᶠ z : ℂ in 𝓝 a,‖A z‖ ≤ ‖A a‖+1 := by
    apply ((hA.continuousAt.norm).tendsto.eventually (gt_mem_nhds (lt_add_one ‖A a‖))).mono
    intro z hz
    exact hz.le
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnorm
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => ∫ θ : ℝ in Ioc 0 Real.pi,regularDensity A a σ r θ)
      (𝓝[>] 0) (𝓝 (∫ θ : ℝ in Ioc 0 Real.pi,γ*A a)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => ‖γ‖*(‖A a‖+1))
    · filter_upwards [regular_continuous hA σ] with r hc
      exact hc.aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin,hr.eventually (gt_mem_nhds hδ)] with r hr0 hrδ
      have hrp : 0<r := hr0
      filter_upwards [] with θ
      have hp : point a σ r θ ∈ Metric.ball a δ := by
        rw [Metric.mem_ball,point_distance,abs_of_pos hrp]
        exact hrδ
      change ‖γ*A (point a σ r θ)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hball hp) (norm_nonneg _)
    · exact (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => ‖γ‖*(‖A a‖+1)) volume 0 Real.pi).1
    · filter_upwards [] with θ
      have hp : ContinuousAt (fun r : ℝ => point a σ r θ) 0 := by
        dsimp [point,radial]
        fun_prop
      have he : point a σ 0 θ=a := by simp [point,radial]
      have hc := hA.continuousAt.comp_of_eq hp he
      simpa only [Function.comp_apply,he,regularDensity,γ] using
        ((hc.const_mul γ).mono_left nhdsWithin_le_nhds)
  have hconst : (∫ θ : ℝ in (0:ℝ)..Real.pi,γ*A a)=
      (Real.pi:ℂ)*γ*A a := by
    rw [intervalIntegral.integral_const]
    simp [Complex.real_smul,mul_assoc]
  simpa only [regularIntegral,←intervalIntegral.integral_of_le Real.pi_pos.le,hconst] using ht

end RWZ.ASFrequencyIndentation
