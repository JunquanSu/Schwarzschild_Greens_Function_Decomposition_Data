import RWZ.SpectralContourPoleCauchy
import Mathlib.Analysis.Meromorphic.Basic

namespace RWZ.SpectralContourPole
open Set Filter Metric Complex
open scoped Topology

/-- Every finite-order meromorphic germ has a literal integrable small
CCW circle. Its value is the actual derivative/factorial Laurent
coefficient of a derived pole-cleared numerator. No simplicity premise. -/
theorem meromorphic_circle {f : ℂ→ℂ} {a : ℂ} (hf : MeromorphicAt f a) :
    ∃ (m : ℕ) (R : ℝ), 0<R ∧
      AnalyticAt ℂ (fun z => (z-a)^(m+1)*f z) a ∧
      ∀ r : ℝ,0<r → r<R → CircleIntegrable f a r ∧
        (∮ z in C(a,r),f z)=(2*Real.pi*I)*
          (iteratedDeriv m (fun z => (z-a)^(m+1)*f z) a/(m.factorial:ℂ)) := by
  obtain ⟨m,hm⟩ := hf
  let g : ℂ→ℂ := fun z => (z-a)^(m+1)*f z
  have hg : AnalyticAt ℂ g a := by
    have hh : AnalyticAt ℂ (fun z : ℂ => (z-a)*((z-a)^m • f z)) a :=
      (analyticAt_id.sub analyticAt_const).mul hm
    convert hh using 1
    funext z
    simp only [smul_eq_mul,pow_succ]
    ring
  obtain ⟨R,hR,hRb⟩ := hg.exists_ball_analyticOnNhd
  refine ⟨m,R,hR,hg,?_⟩
  intro r hr hrR
  have hGc : AnalyticOnNhd ℂ g (closedBall a r) :=
    fun z hz => hRb z (closedBall_subset_ball hrR hz)
  have hz0 {z : ℂ} (hz : z∈sphere a r) : z≠a := by
    intro he
    simp only [he,mem_sphere,dist_self] at hz
    linarith
  have he {z : ℂ} (hz : z∈sphere a r) : f z=g z/(z-a)^(m+1) := by
    dsimp [g]
    field_simp [sub_ne_zero.mpr (hz0 hz)]
  have hcont : ContinuousOn (fun z=>g z/(z-a)^(m+1)) (sphere a r) := by
    intro z hz
    exact ((hGc z (sphere_subset_closedBall hz)).div
      ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.mpr (hz0 hz)))).continuousAt.continuousWithinAt
  refine ⟨(hcont.congr (fun z hz => he hz)).circleIntegrable hr.le,?_⟩
  rw [circleIntegral.integral_congr hr.le (fun z hz => he hz)]
  exact local_high_cauchy hr hGc m

end RWZ.SpectralContourPole
