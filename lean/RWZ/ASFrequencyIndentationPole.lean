import RWZ.ASFrequencyIndentationRegular

namespace RWZ.ASFrequencyIndentation
open Complex Real Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def density (f : ℂ→ℂ) (a : ℂ) (σ r θ : ℝ) : ℂ :=
  f (point a σ r θ)*tangent σ r θ

noncomputable def arcIntegral (f : ℂ→ℂ) (a : ℂ) (σ r : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..Real.pi,density f a σ r θ

/-- Actual strict-bank overlap transfers uniformly to every interior
point of sufficiently small half-arcs. Real endpoint assignments are
removed only as an angular null set. -/
theorem density_eventually_ae {A f : ℂ→ℂ} {a : ℂ} (ha : a.im=0)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (he : A =ᶠ[𝓝[rayDampingDomain σ] a] (fun s => (s-a)*f s)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ θ : ℝ, θ ∈ uIoc 0 Real.pi →
      density f a σ r θ=regularDensity A a σ r θ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hr.eventually (gt_mem_nhds hδ)] with r hr0 hrδ
  have hrp : 0<r := hr0
  have hn : ∀ᵐ θ : ℝ, θ≠Real.pi := by rw [ae_iff]; simp
  filter_upwards [hn] with θ hθπ hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  have hi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1,lt_of_le_of_ne hθ.2 hθπ⟩
  have hp : point a σ r θ ∈ Metric.ball a δ := by
    rw [Metric.mem_ball,point_distance,abs_of_pos hrp]
    exact hrδ
  have heq := hball ⟨hp,point_in_bank ha hσ hrp hi⟩
  dsimp only [density,regularDensity,tangent]
  rw [heq]
  dsimp [point]
  ring

/-- Generic contour instrument. Its analytic numerator and overlap are
proved physical inputs in the later actual RW/Z wrappers; they are not
the desired half-arc conclusion. Genuine integrability is included. -/
theorem arc_of_analytic_numerator {A f : ℂ→ℂ} {a : ℂ}
    (ha : a.im=0) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (hA : AnalyticAt ℂ A a)
    (he : A =ᶠ[𝓝[rayDampingDomain σ] a] (fun s => (s-a)*f s)) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,IntervalIntegrable (density f a σ r) volume 0 Real.pi) ∧
    Tendsto (arcIntegral f a σ) (𝓝[>] 0)
      (𝓝 ((Real.pi:ℂ)*(-((σ:ℂ)*Complex.I))*A a)) := by
  have hEq := density_eventually_ae ha hσ he
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntervalIntegrable (density f a σ r) volume 0 Real.pi := by
    filter_upwards [hEq,regular_continuous hA σ] with r hr hc
    have her : density f a σ r =ᵐ[volume.restrict (uIoc 0 Real.pi)] regularDensity A a σ r := by
      change ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 Real.pi),
        density f a σ r θ=regularDensity A a σ r θ
      exact (ae_restrict_iff' measurableSet_uIoc).mpr hr
    exact (hc.intervalIntegrable _ _).congr her.symm
  have hiEq : arcIntegral f a σ =ᶠ[𝓝[>] (0:ℝ)] regularIntegral A a σ := by
    filter_upwards [hEq] with r hr
    exact intervalIntegral.integral_congr_ae hr
  exact ⟨hI,(regular_limit hA σ).congr' hiEq.symm⟩

end RWZ.ASFrequencyIndentation
