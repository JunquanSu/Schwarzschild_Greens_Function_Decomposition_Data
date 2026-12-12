import RWZ.HorizonDiskBoundsGap
import RWZ.GreenKernelClosedContinuationCanonical

namespace RWZ
open Real Complex Set Filter Metric Finset
open scoped Topology
set_option maxHeartbeats 1000000

/-- Local coefficient stability follows from the primitive source majorant
and finite-prefix rational analyticity at the actual nonresonant parameter.
The resulting estimate is proved here, not a solution-bound hypothesis. -/
theorem horizon_disk_bounds_coeff_uniform (w : ℕ → ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (s0 : ℂ) (hs0 : HorizonNonresonant s0) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝 s0, ∀ m, ‖physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  let S := ‖s0‖+1
  obtain ⟨M,hM⟩ := exists_nat_gt (2*S+C+1)
  let P := 1+∑ l ∈ range M, (‖physicalFrobeniusCoeff w s0 l‖+1)/R^l
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun l _ => div_nonneg (by positivity) (pow_pos hR l).le)
  have hfinite : ∀ᶠ s in 𝓝 s0, ∀ l ∈ range M, ‖physicalFrobeniusCoeff w s l‖ ≤ P*R^l := by
    rw [eventually_all_finset]
    intro l hl
    have hcont := (physical_frobenius_coeff_analytic w l s0 (fun j hj _ => hs0 j hj)).continuousAt.norm
    have hb := hcont.eventually (eventually_lt_nhds (lt_add_one ‖physicalFrobeniusCoeff w s0 l‖))
    filter_upwards [hb] with s hs
    have hp := single_le_sum (fun l (_ : l ∈ range M) =>
      div_nonneg (show 0 ≤ ‖physicalFrobeniusCoeff w s0 l‖+1 by positivity) (pow_pos hR l).le) hl
    have he : ‖physicalFrobeniusCoeff w s0 l‖+1 ≤ P*R^l := by
      apply (div_le_iff₀ (pow_pos hR l)).mp
      dsimp [P]
      linarith
    exact hs.le.trans he
  have hS : ∀ᶠ s in 𝓝 s0, ‖s‖ ≤ S :=
    (continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_add_one ‖s0‖))).mono (fun _ h => h.le)
  refine ⟨P,lt_of_lt_of_le zero_lt_one hP,?_⟩
  filter_upwards [hfinite,hS] with s hf hs
  apply physical_frobenius_uniform_tail w _ s M hC hR (le_trans zero_le_one hP) hs hM hw
  · intro l hl; exact hf l (mem_range.mpr hl)
  · intro m hm
    have h := physical_frobenius_regularized_recurrence w s (s-1) hm
    simpa only [sub_sub_cancel,one_mul] using h

/-- Parameter analyticity of EACH actual convergent Euler row. The open
sine-clear set excludes every possible coefficient denominator zero. -/
theorem horizon_disk_bounds_euler_analytic (w : ℕ → ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1) (s0 : ℂ)
    (hs0 : Real.sin (2*Real.pi*s0.re) ≠ 0) :
    AnalyticAt ℂ (fun s => physicalFrobeniusEulerSum w s k z) s0 := by
  obtain ⟨P,hP,hb⟩ := horizon_disk_bounds_coeff_uniform w hC hR hw s0
    (horizon_disk_bounds_sine_nonresonant s0 hs0).2.1
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp hb
  let U : Set ℂ := ball s0 δ ∩ {s | Real.sin (2*Real.pi*s.re) ≠ 0}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hsU : s0 ∈ U := ⟨mem_ball_self hδ,hs0⟩
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (F := fun (m : ℕ) (s : ℂ) => (m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m)
    (fun m s hs => (((physical_frobenius_coeff_analytic w m s
      (fun j hj _ => (horizon_disk_bounds_sine_nonresonant s hs.2).2.1 j hj)).differentiableAt.const_mul
        ((m:ℂ)^k)).mul_const (z^m)).differentiableWithinAt) hU
    (fun m s hs => by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hδb hs.1 m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
  exact hd.analyticOnNhd hU s0 hsU

/-- FIXED-real-X actual two-row state analyticity from a FIXED source
anchor and entire physical propagator, not a moving-anchor holomorphy. -/
theorem horizon_disk_bounds_canonical_state_analytic (d : PhysicalHorizonExpansion)
    (X : ℝ) (s0 : ℂ) (hs0 : Real.sin (2*Real.pi*s0.re) ≠ 0) :
    AnalyticAt ℂ (fun s => canonicalHorizonState d s X) s0 := by
  let a := horizonExpansionAnchor d
  have ha : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by
    have h := horizon_expansion_domain d a (by dsimp [a,horizonExpansionAnchor]; linarith)
    simpa [Complex.norm_exp] using h
  have hF := horizon_disk_bounds_euler_analytic d.w d.C_pos d.R_pos d.bound 0 ha s0 hs0
  have hG := horizon_disk_bounds_euler_analytic d.w d.C_pos d.R_pos d.bound 1 ha s0 hs0
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*(a:ℂ))) s0 := by fun_prop
  have hH : AnalyticAt ℂ (fun s => physicalFrobeniusHorizon d.w s a) s0 := hp.mul hF
  have hJ : AnalyticAt ℂ (fun s => physicalFrobeniusHorizonState d.w s a) s0 :=
    hp.mul ((analyticAt_id.mul hF).add hG)
  have hP := physical_radial_propagator_entire d.continuous a X
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator d.V s a X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  have h1 := (hc (1,0)).analyticAt s0
  have h2 := (hc (0,1)).analyticAt s0
  have h := (hH.smul h1).add (hJ.smul h2)
  convert h using 1
  funext s
  exact physical_radial_propagator_columns d.V s a X _ _

theorem horizon_disk_bounds_canonical_rows_analytic (d : PhysicalHorizonExpansion)
    (X : ℝ) (s0 : ℂ) (hs0 : Real.sin (2*Real.pi*s0.re) ≠ 0) :
    AnalyticAt ℂ (fun s => canonicalHorizon d s X) s0 ∧
      AnalyticAt ℂ (fun s => deriv (canonicalHorizon d s) X/s) s0 := by
  have ht := horizon_disk_bounds_canonical_state_analytic d X s0 hs0
  have h0 := (horizon_disk_bounds_sine_nonresonant s0 hs0).1
  constructor
  · exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (canonicalHorizonState d s0 X)).comp (f := fun s : ℂ => canonicalHorizonState d s X) ht
  · have hj := (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (canonicalHorizonState d s0 X)).comp (f := fun s : ℂ => canonicalHorizonState d s X) ht).div
      analyticAt_id h0
    convert hj using 1
    funext s
    change deriv (continuedHorizon d.V d.w (horizonExpansionAnchor d) s) X/s =
      continuedHorizonDerivative d.V d.w (horizonExpansionAnchor d) s X/s
    rw [(continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv]

end RWZ
