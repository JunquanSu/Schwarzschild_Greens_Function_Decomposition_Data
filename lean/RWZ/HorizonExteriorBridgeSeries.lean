import RWZ.HorizonExteriorBridgeBounds
import RWZ.HorizonExteriorBridgeIntegral

/-! Holomorphic endpoint dependence of the actual ordered finite-path
propagator. Local factorial convergence uses the physical strip Q. -/
namespace RWZ
open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology Interval
set_option maxHeartbeats 1000000

theorem horizon_exterior_bridge_term_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    ∀ n t, DifferentiableOn ℂ
      (fun X => propagationTerm (horizonExteriorBridgeGenerator p ell s X) n t) horizonExteriorStateStrip := by
  intro n
  induction n with
  | zero => intro t; exact differentiableOn_const _
  | succ n ih =>
    intro t w hw
    obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball horizon_exterior_state_strip_open hw
    obtain ⟨K,hK,hb⟩ := horizon_exterior_bridge_generator_uniform_bound p ell hell s hball
    let F : ℂ → ℝ → (RadialState →L[ℂ] RadialState) := fun X =>
      (uIoc 0 t).indicator (fun u => (horizonExteriorBridgeGenerator p ell s X u).comp
        (propagationTerm (horizonExteriorBridgeGenerator p ell s X) n u))
    let D := K*((K*|t|)^n/(n.factorial:ℝ))
    let B : ℝ → ℝ := (uIoc 0 t).indicator (fun _ => D)
    have hm (X : ℂ) (hX : X∈horizonExteriorStateStrip) : AEStronglyMeasurable (F X) := by
      apply AEStronglyMeasurable.indicator _ measurableSet_uIoc
      exact ((horizon_exterior_bridge_generator_continuous p ell hell hX).clm_comp
        (propagation_term_continuous (horizon_exterior_bridge_generator_continuous p ell hell hX) n)).aestronglyMeasurable
    have hd (u : ℝ) : DifferentiableOn ℂ (fun X => F X u) horizonExteriorStateStrip := by
      by_cases hu : u∈uIoc 0 t
      · simp only [F,indicator_of_mem hu]
        exact (horizon_exterior_bridge_generator_analytic p ell hell s u).differentiableOn.clm_comp (ih u)
      · simp only [F,indicator_of_not_mem hu]
        exact differentiableOn_const _
    have hB : Integrable B :=
      (integrable_indicator_iff measurableSet_uIoc).mpr
        (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
    have hbound (X : ℂ) (hX : X∈closedBall w (2*r)) (u : ℝ) : ‖F X u‖≤B u := by
      by_cases hu : u∈uIoc 0 t
      · simp only [F,B,indicator_of_mem hu]
        have huT : u∈uIcc 0 t := Ioc_subset_Icc_self hu
        have htu : |u|≤|t| := by simpa using abs_sub_left_of_mem_uIcc huT
        have hpn := propagation_term_bound
          (horizon_exterior_bridge_generator_continuous p ell hell (hball hX)) hK
          (fun v _ => hb X hX v) n u huT
        have hpn' : ‖propagationTerm (horizonExteriorBridgeGenerator p ell s X) n u‖≤
            (K*|t|)^n/(n.factorial:ℝ) := hpn.trans
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htu hK) n) (by positivity))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hb X hX u) hpn' (norm_nonneg _) hK)
      · simp only [F,B,indicator_of_not_mem hu]
        exact norm_zero.le
    have hdiff := horizon_exterior_bridge_integral_analytic horizon_exterior_state_strip_open hr hball hm hd hB hbound
    have heq : (fun X => propagationTerm (horizonExteriorBridgeGenerator p ell s X) (n+1) t)=
        fun X => (if (0:ℝ)≤t then 1 else -1 : ℝ) • ∫ u, F X u := by
      funext X
      simp only [propagationTerm,intervalIntegral_eq_integral_uIoc,F]
      congr 1
      exact (MeasureTheory.integral_indicator measurableSet_uIoc).symm
    rw [heq]
    exact (hdiff.const_smul _).differentiableWithinAt

noncomputable def horizonExteriorBridgePropagator (p : Parity) (ell : ℕ) (s X : ℂ) :
    RadialState →L[ℂ] RadialState := propagationSeries (horizonExteriorBridgeGenerator p ell s X) 1

theorem horizon_exterior_bridge_propagator_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    AnalyticOnNhd ℂ (horizonExteriorBridgePropagator p ell s) horizonExteriorStateStrip := by
  apply DifferentiableOn.analyticOnNhd _ horizon_exterior_state_strip_open
  intro w hw
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball horizon_exterior_state_strip_open hw
  obtain ⟨K,hK,hb⟩ := horizon_exterior_bridge_generator_uniform_bound p ell hell s hball
  have hsub : ball w r⊆closedBall w (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hg := Real.summable_pow_div_factorial K
  have hdiff (n : ℕ) : DifferentiableOn ℂ
      (fun X => propagationTerm (horizonExteriorBridgeGenerator p ell s X) n 1) (ball w r) :=
    (horizon_exterior_bridge_term_analytic p ell hell s n 1).mono (hsub.trans hball)
  have hbound (n : ℕ) (X : ℂ) (hX : X∈ball w r) :
      ‖propagationTerm (horizonExteriorBridgeGenerator p ell s X) n 1‖≤K^n/(n.factorial:ℝ) := by
    simpa only [abs_one,mul_one] using propagation_term_bound
      (horizon_exterior_bridge_generator_continuous p ell hell (hball (hsub hX))) hK
      (fun u _ => hb X (hsub hX) u) n 1 right_mem_uIcc
  exact ((Complex.differentiableOn_tsum_of_summable_norm hg hdiff isOpen_ball hbound).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

end RWZ
