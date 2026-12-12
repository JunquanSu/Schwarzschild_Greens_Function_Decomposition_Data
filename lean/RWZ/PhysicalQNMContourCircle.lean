import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace RWZ.PhysicalQNMContour
open Set Filter Metric Complex Real
open scoped Topology

/-- Local Cauchy instrument for a simple analytic denominator. Physical
root/simple-W inputs are derived in the later actual high-QNM wrapper. -/
theorem analytic_simple_circle {N W : ℂ→ℂ} {a : ℂ}
    (hN : AnalyticAt ℂ N a) (hW : AnalyticAt ℂ W a)
    (hW0 : W a=0) (hW1 : deriv W a≠0) :
    ∃ R0 : ℝ,0<R0 ∧ ∀ r : ℝ,0<r → r<R0 →
      (∀ z ∈ sphere a r,W z≠0) ∧ CircleIntegrable (fun z => N z/W z) a r ∧
        (∮ z in C(a,r),N z/W z)=(2*Real.pi*Complex.I)*N a/deriv W a := by
  let Q := dslope W a
  have hQ : AnalyticAt ℂ Q a :=
    (hW.hasFPowerSeriesAt.has_fpower_series_dslope_fslope).analyticAt
  have hQa : Q a≠0 := by simpa only [Q,dslope_same] using hW1
  let B : ℂ→ℂ := fun z => N z/Q z
  have hB : AnalyticAt ℂ B a := hN.div hQ hQa
  obtain ⟨δB,hδB,hBb⟩ := hB.exists_ball_analyticOnNhd
  obtain ⟨δQ,hδQ,hQb⟩ := Metric.mem_nhds_iff.mp (hQ.continuousAt.eventually_ne hQa)
  have hfac {z : ℂ} (hz : z≠a) : W z=(z-a)*Q z := by
    dsimp [Q]
    rw [dslope_of_ne _ hz,slope_fun_def_field,hW0]
    simp only [sub_zero]
    field_simp [sub_ne_zero.mpr hz]
  have heq {z : ℂ} (hz : z≠a) : N z/W z=(z-a)⁻¹ • B z := by
    rw [hfac hz]
    dsimp [B]
    simp only [smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨min δB δQ,lt_min hδB hδQ,?_⟩
  intro r hr hr0
  have hrB := hr0.trans_le (min_le_left δB δQ)
  have hrQ := hr0.trans_le (min_le_right δB δQ)
  have hz0 {z : ℂ} (hz : z∈sphere a r) : z≠a := by
    intro he
    simp only [he,mem_sphere,dist_self] at hz
    linarith
  have hBn : AnalyticOnNhd ℂ B (closedBall a r) :=
    fun z hz => hBb z (closedBall_subset_ball hrB hz)
  have hCont : ContinuousOn (fun z => (z-a)⁻¹ • B z) (sphere a r) := by
    intro z hz
    exact (((analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (hz0 hz))).mul (hBn z (sphere_subset_closedBall hz))).continuousAt.continuousWithinAt
  refine ⟨?_,(hCont.congr (fun z hz => heq (hz0 hz))).circleIntegrable hr.le,?_⟩
  · intro z hz
    rw [hfac (hz0 hz)]
    exact mul_ne_zero (sub_ne_zero.mpr (hz0 hz)) (hQb (sphere_subset_ball hrQ hz))
  · rw [circleIntegral.integral_congr hr.le (fun z hz => heq (hz0 hz))]
    have hBd : DifferentiableOn ℂ B (closedBall a r) :=
      fun z hz => (hBn z hz).differentiableAt.differentiableWithinAt
    have hc := hBd.circleIntegral_sub_inv_smul (mem_ball_self hr)
    rw [hc]
    dsimp [B,Q]
    simp only [dslope_same,smul_eq_mul]
    ring

end RWZ.PhysicalQNMContour
