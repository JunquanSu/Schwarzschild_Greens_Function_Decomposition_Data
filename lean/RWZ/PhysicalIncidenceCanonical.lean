import RWZ.PhysicalIncidence
import RWZ.SpecialFrequencyFullKernelAnalytic
import Mathlib.Analysis.Normed.Group.Tannery

/-! Ordinary nonresonant parameter continuity, consuming frozen generic
primitive-coefficient bounds read-only. No HorizonDisk estimates or
physical incidence/matching bounds are constructed here. Resonances are
excluded explicitly; assigned values are not continuous finite parts.
-/
namespace RWZ.PhysicalIncidence
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

theorem euler_continuous_nonresonant (w : ℕ → ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) {s0 : ℂ} (hn : HorizonNonresonant s0) :
    ContinuousAt (fun s => physicalFrobeniusEulerSum w s k z) s0 := by
  obtain ⟨P,hP,hb⟩ := horizon_disk_bounds_coeff_uniform w hC hR hw s0 hn
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have ht (m : ℕ) : Tendsto
      (fun s => (m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m) (𝓝 s0)
      (𝓝 ((m:ℂ)^k*physicalFrobeniusCoeff w s0 m*z^m)) :=
    ((physical_frobenius_coeff_analytic w m s0 (fun j hj _ => hn j hj)).continuousAt.tendsto.const_mul
      ((m:ℂ)^k)).mul_const (z^m)
  have hbound : ∀ᶠ s in 𝓝 s0, ∀ m : ℕ,
      ‖(m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m‖ ≤ P*((m:ℝ)^k*(R*‖z‖)^m) := by
    filter_upwards [hb] with s hs
    intro m
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs m) (by positivity)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  exact tendsto_tsum_of_dominated_convergence hg ht hbound

theorem canonical_state_continuous_nonresonant (d : PhysicalHorizonExpansion)
    (X : ℝ) {s0 : ℂ} (hn : HorizonNonresonant s0) :
    ContinuousAt (fun s => canonicalHorizonState d s X) s0 := by
  let a := horizonExpansionAnchor d
  have ha : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by
    have h := horizon_expansion_domain d a (by dsimp [a,horizonExpansionAnchor]; linarith)
    simpa [Complex.norm_exp] using h
  have hF := euler_continuous_nonresonant d.w d.C_pos d.R_pos d.bound 0 ha hn
  have hG := euler_continuous_nonresonant d.w d.C_pos d.R_pos d.bound 1 ha hn
  have hp : ContinuousAt (fun s : ℂ => Complex.exp (s*(a:ℂ))) s0 := by fun_prop
  have hH : ContinuousAt (fun s => physicalFrobeniusHorizon d.w s a) s0 := hp.mul hF
  have hJ : ContinuousAt (fun s => physicalFrobeniusHorizonState d.w s a) s0 :=
    hp.mul ((continuousAt_id.mul hF).add hG)
  have hP := physical_radial_propagator_entire d.continuous a X
  have hc (v : RadialState) : ContinuousAt (fun s => physicalRadialPropagator d.V s a X v) s0 :=
    ((hP s0).clm_apply (differentiableAt_const v)).continuousAt
  have hh := (hH.smul (hc (1,0))).add (hJ.smul (hc (0,1)))
  convert hh using 1
  funext s
  exact physical_radial_propagator_columns d.V s a X _ _

theorem H_rows_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) {s0 : ℂ} (hn : HorizonNonresonant s0) :
    ContinuousAt (fun s => (ContinuedUP.incoming p ell hell s).value X) s0 ∧
      ContinuousAt (fun s => deriv (ContinuedUP.incoming p ell hell s).value X) s0 := by
  let d := horizonUpperModesExpansion p ell hell
  have hc := canonical_state_continuous_nonresonant d X hn
  constructor
  · exact hc.fst
  · convert hc.snd using 1
    funext s
    exact (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv

theorem H_rows_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (σ : ℝ) {s0 : ℂ} (hd : s0 ∈ rayDampingDomain σ) :
    AnalyticAt ℂ (fun s => (ContinuedUP.incoming p ell hell s).value X) s0 ∧
      AnalyticAt ℂ (fun s => deriv (ContinuedUP.incoming p ell hell s).value X) s0 :=
  full_kernel_canonical_rows_analytic (horizonUpperModesExpansion p ell hell) X σ hd

end RWZ.PhysicalIncidence

#print axioms RWZ.PhysicalIncidence.euler_continuous_nonresonant
#print axioms RWZ.PhysicalIncidence.H_rows_continuous
#print axioms RWZ.PhysicalIncidence.H_rows_strict_analytic
