import RWZ.SpecialFrequencyFullKernelRW
import RWZ.ExteriorParityStrength
import RWZ.DarbouxKernel

namespace RWZ
open Set Filter Metric Finset ExteriorJost
open scoped Topology
set_option maxHeartbeats 1800000

/-- Strict bank points exclude EVERY real horizon resonance. -/
theorem full_kernel_bank_nonresonant {σ : ℝ} {s : ℂ}
    (hd : s ∈ rayDampingDomain σ) : HorizonNonresonant s := by
  intro m hm he
  have hi := congrArg Complex.im he
  norm_num at hi
  have him : s.im = 0 := by linarith
  have hz : (damping s σ).re = 0 := by simp [damping,speed,Complex.mul_re,him]
  change 0 < (damping s σ).re at hd
  linarith

/-- Local frequency analyticity of the actual Euler row on a strict bank,
using the EXISTING primitive-source coefficient majorant. -/
theorem full_kernel_bank_euler_analytic (w : ℕ → ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) {s0 : ℂ}
    (sig : ℝ) (hs0 : s0 ∈ rayDampingDomain sig) :
    AnalyticAt ℂ (fun s => physicalFrobeniusEulerSum w s k z) s0 := by
  obtain ⟨P,hP,hb⟩ := horizon_disk_bounds_coeff_uniform w hC hR hw s0
    (full_kernel_bank_nonresonant hs0)
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp hb
  let U : Set ℂ := ball s0 δ ∩ rayDampingDomain sig
  have hU : IsOpen U := isOpen_ball.inter (ray_damping_domain_open sig)
  have hsU : s0 ∈ U := ⟨mem_ball_self hδ,hs0⟩
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (F := fun (m : ℕ) (s : ℂ) => (m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m)
    (fun m s hs => (((physical_frobenius_coeff_analytic w m s
      (fun j hj _ => full_kernel_bank_nonresonant hs.2 j hj)).differentiableAt.const_mul
        ((m:ℂ)^k)).mul_const (z^m)).differentiableWithinAt) hU
    (fun m s hs => by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hδb hs.1 m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
  exact hd.analyticOnNhd hU s0 hsU

theorem full_kernel_canonical_bank_analytic (d : PhysicalHorizonExpansion)
    (X : ℝ) (σ : ℝ) {s0 : ℂ} (hs0 : s0 ∈ rayDampingDomain σ) :
    AnalyticAt ℂ (fun s => canonicalHorizonState d s X) s0 := by
  let a := horizonExpansionAnchor d
  have ha : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by
    have h := horizon_expansion_domain d a (by dsimp [a,horizonExpansionAnchor]; linarith)
    simpa [Complex.norm_exp] using h
  have hF := full_kernel_bank_euler_analytic d.w d.C_pos d.R_pos d.bound 0 ha σ hs0
  have hG := full_kernel_bank_euler_analytic d.w d.C_pos d.R_pos d.bound 1 ha σ hs0
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*(a:ℂ))) s0 := by fun_prop
  have hH : AnalyticAt ℂ (fun s => physicalFrobeniusHorizon d.w s a) s0 := hp.mul hF
  have hJ : AnalyticAt ℂ (fun s => physicalFrobeniusHorizonState d.w s a) s0 :=
    hp.mul ((analyticAt_id.mul hF).add hG)
  have hP := physical_radial_propagator_entire d.continuous a X
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator d.V s a X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  have hh := (hH.smul ((hc (1,0)).analyticAt s0)).add
    (hJ.smul ((hc (0,1)).analyticAt s0))
  convert hh using 1
  funext s
  exact physical_radial_propagator_columns d.V s a X _ _

theorem full_kernel_canonical_rows_analytic (d : PhysicalHorizonExpansion)
    (X : ℝ) (σ : ℝ) {s0 : ℂ} (hs0 : s0 ∈ rayDampingDomain σ) :
    AnalyticAt ℂ (fun s => canonicalHorizon d s X) s0 ∧
    AnalyticAt ℂ (fun s => deriv (canonicalHorizon d s) X) s0 := by
  have h := full_kernel_canonical_bank_analytic d X σ hs0
  constructor
  · exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h
  · have hh := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h
    convert hh using 1
    funext s
    exact (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv

end RWZ
