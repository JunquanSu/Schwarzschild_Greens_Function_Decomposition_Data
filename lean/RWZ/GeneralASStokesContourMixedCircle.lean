import RWZ.GeneralASStokesContourCauchy
import RWZ.GeneralASStokesContourTaylor

namespace RWZ
open Set Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 1700000

theorem gasc_circle_zero_regular {z:ℂ} (hz:z∈sphere (0:ℂ) 2) : z≠0 := by
  intro he
  rw [he] at hz
  norm_num [mem_sphere] at hz

noncomputable def gascMixedCircle (f:ℂ→ℂ) (n:ℕ) : ℂ :=
  ∮ z in C((0:ℂ),2),f z/(z*(z-1)^n)

theorem gasc_mixed_integrable (f:ℂ→ℂ) (hf:Continuous f) (n:ℕ) :
    CircleIntegrable (fun z:ℂ => f z/(z*(z-1)^n)) 0 2 :=
  (hf.continuousOn.div (continuous_id.mul ((continuous_id.sub continuous_const).pow n)).continuousOn
    (fun z hz => mul_ne_zero (gasc_circle_zero_regular hz) (pow_ne_zero n (gasc_circle_one_regular hz)))).circleIntegrable (by norm_num)

theorem gasc_mixed_circle_zero (f:ℂ→ℂ) (hf:Differentiable ℂ f) :
    gascMixedCircle f 0=2*Real.pi*Complex.I*f 0 := by
  simpa only [gascMixedCircle,pow_zero,mul_one,sub_zero,smul_eq_mul,inv_mul_eq_div] using
    hf.differentiableOn.circleIntegral_sub_inv_smul (c:=(0:ℂ)) (R:=2) (w:=(0:ℂ))
      (by norm_num [mem_ball,dist_zero_right])

/-- Exact partial-fraction recurrence on the enclosing circle. -/
theorem gasc_mixed_circle_step (f:ℂ→ℂ) (hf:Continuous f) (n:ℕ) :
    gascMixedCircle f (n+1)=(∮ z in C((0:ℂ),2),f z/(z-1)^(n+1))-gascMixedCircle f n := by
  have hJ : CircleIntegrable (fun z:ℂ => f z/(z-1)^(n+1)) 0 2 :=
    (hf.continuousOn.div ((continuous_id.sub continuous_const).pow _).continuousOn
      (fun z hz => pow_ne_zero _ (gasc_circle_one_regular hz))).circleIntegrable (by norm_num)
  calc
    _ = ∮ z in C((0:ℂ),2), (f z/(z-1)^(n+1)-f z/(z*(z-1)^n)) := by
      apply circleIntegral.integral_congr (by norm_num : (0:ℝ)≤2)
      intro z hz
      have h0 := gasc_circle_zero_regular hz
      have h1 := gasc_circle_one_regular hz
      simp only [pow_succ]
      field_simp [h0,h1]
      <;> ring
    _ = _ := circleIntegral.integral_sub hJ (gasc_mixed_integrable f hf n)

/-- Actual mixed-pole circle formula expressed in a local analytic
Taylor coefficient. This makes the two singularities' contributions
explicit without any desired local residue value premise. -/
theorem gasc_mixed_circle_formula (f:ℂ→ℂ) (hf:Differentiable ℂ f) (n:ℕ) :
    gascMixedCircle f (n+1)=2*Real.pi*Complex.I*
      ((-1:ℂ)^(n+1)*f 0+miracleJet (gascOneQuotient f) n) := by
  induction n with
  | zero =>
    rw [gasc_mixed_circle_step f hf.continuous 0,gasc_circle_high_cauchy 0 f hf,
      gasc_mixed_circle_zero f hf,gasc_one_quotient_coeff_zero]
    simp only [Nat.zero_add,pow_one,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    ring
  | succ n ih =>
    rw [gasc_mixed_circle_step f hf.continuous (n+1),gasc_circle_high_cauchy (n+1) f hf,ih]
    have hc := gasc_one_quotient_coeff_succ f (hf.analyticAt 1) n
    rw [←hc]
    rw [pow_succ]
    ring

end RWZ
