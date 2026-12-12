import RWZ.HorizonSplitResidueWronskian

namespace RWZ
open Set Filter Finset Metric
open scoped Topology
set_option maxHeartbeats 1000000

/-- A proved common coefficient majorant near every positive frequency.
Only primitive potential coefficients enter; no solution regularity or
residue conclusion is supplied by the caller. -/
theorem horizon_positive_coeff_uniform (w : ℕ → ℂ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (s0 : ℂ) (hs0 : 0 < s0.re) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ s in 𝓝 s0, ∀ m, ‖physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
  let S := ‖s0‖+1
  obtain ⟨M,hM⟩ := exists_nat_gt (2*S+C+1)
  let P := 1+∑ l ∈ range M, (‖physicalFrobeniusCoeff w s0 l‖+1)/R^l
  have hP : 1 ≤ P := by
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun l _ => div_nonneg (by positivity) (pow_pos hR l).le)
  have hfinite : ∀ᶠ s in 𝓝 s0, ∀ l ∈ range M,
      ‖physicalFrobeniusCoeff w s l‖ ≤ P*R^l := by
    rw [eventually_all_finset]
    intro l hl
    have hcont := (physical_frobenius_coeff_analytic w l s0
      (fun j hj _ => (positive_parameter_nonresonant s0 hs0).2 j hj)).continuousAt.norm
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
  · intro l hl
    exact hf l (mem_range.mpr hl)
  · intro m hm
    have h := physical_frobenius_regularized_recurrence w s (s-1) hm
    simpa only [sub_sub_cancel,one_mul] using h

theorem horizon_positive_euler_analytic (w : ℕ → ℂ) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (k : ℕ) {z : ℂ} (hz : R*‖z‖ < 1)
    (s0 : ℂ) (hs0 : 0 < s0.re) :
    AnalyticAt ℂ (fun s => physicalFrobeniusEulerSum w s k z) s0 := by
  obtain ⟨P,hP,hb⟩ := horizon_positive_coeff_uniform w hC hR hw s0 hs0
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp hb
  let U : Set ℂ := ball s0 δ ∩ {s | 0 < s.re}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hsU : s0 ∈ U := ⟨mem_ball_self hδ,hs0⟩
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖z‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (F := fun (m : ℕ) (s : ℂ) => (m:ℂ)^k*physicalFrobeniusCoeff w s m*z^m)
    (fun m s hs => (((physical_frobenius_coeff_analytic w m s
      (fun j hj _ => (positive_parameter_nonresonant s hs.2).2 j hj)).differentiableAt.const_mul ((m:ℂ)^k)).mul_const
      (z^m)).differentiableWithinAt) hU
    (fun m s hs => by
      rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,norm_pow]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖z‖^m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hδb hs.1 m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring)
  exact hd.analyticOnNhd hU s0 hsU

/-- The regular factor at +N/2 is actually holomorphic, at every finite
observer. This is the missing input needed for split-product residues. -/
theorem horizon_canonical_positive_analytic (d : PhysicalHorizonExpansion) (X : ℝ)
    (s0 : ℂ) (hs0 : 0 < s0.re) : AnalyticAt ℂ (fun s => canonicalHorizon d s X) s0 := by
  let a := horizonExpansionAnchor d
  have ha : d.R*‖-Complex.exp (a:ℂ)‖ < 1 := by
    have h := horizon_expansion_domain d a (by dsimp [a,horizonExpansionAnchor]; linarith)
    simpa [Complex.norm_exp] using h
  have hF := horizon_positive_euler_analytic d.w d.C_pos d.R_pos d.bound 0 ha s0 hs0
  have hG := horizon_positive_euler_analytic d.w d.C_pos d.R_pos d.bound 1 ha s0 hs0
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*(a:ℂ))) s0 := by fun_prop
  have hH : AnalyticAt ℂ (fun s => physicalFrobeniusHorizon d.w s a) s0 := hp.mul hF
  have hJ : AnalyticAt ℂ (fun s => physicalFrobeniusHorizonState d.w s a) s0 :=
    hp.mul ((analyticAt_id.mul hF).add hG)
  have hP := physical_radial_propagator_entire d.continuous a X
  have hc (v : RadialState) : Differentiable ℂ (fun s => physicalRadialPropagator d.V s a X v) :=
    fun s => (hP s).clm_apply (differentiableAt_const v)
  have h1 := (hc (1,0)).fst.analyticAt s0
  have h2 := (hc (0,1)).fst.analyticAt s0
  have h := (hH.mul h1).add (hJ.mul h2)
  convert h using 1
  funext s
  change (physicalRadialPropagator d.V s a X (physicalFrobeniusHorizon d.w s a,physicalFrobeniusHorizonState d.w s a)).1 = _
  rw [physical_radial_propagator_columns]
  rfl

end RWZ
