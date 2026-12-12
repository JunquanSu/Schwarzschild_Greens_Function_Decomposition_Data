import RWZ.ExteriorCollarGenerator
import RWZ.ExteriorCollarParameter

namespace RWZ.ExteriorCollar
open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology Interval

theorem descent_term_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B : ℝ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1) :
    ∀ n t, DifferentiableOn ℂ (fun s => propagationTerm (descentGenerator p ell h B sig s) n t) nonzeroFrequency := by
  intro n
  induction n with
  | zero => intro t; exact differentiableOn_const _
  | succ n ih =>
    intro t w hw
    obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball nonzero_frequency_open hw
    obtain ⟨K,hK,hb⟩ := descent_generator_disk_bound p ell hell hh B hsig hr hball t
    let F : ℂ → ℝ → (RadialState →L[ℂ] RadialState) := fun s =>
      (uIoc 0 t).indicator (fun u => (descentGenerator p ell h B sig s u).comp
        (propagationTerm (descentGenerator p ell h B sig s) n u))
    let D := K*((K*|t|)^n/(n.factorial:ℝ))
    let A : ℝ → ℝ := (uIoc 0 t).indicator (fun _ => D)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hm (s : ℂ) (_hs : s ∈ nonzeroFrequency) : AEStronglyMeasurable (F s) := by
      apply AEStronglyMeasurable.indicator _ measurableSet_uIoc
      exact ((descent_generator_continuous p ell hell hh B sig s).clm_comp
        (propagation_term_continuous (descent_generator_continuous p ell hell hh B sig s) n)).aestronglyMeasurable
    have hd (u : ℝ) : DifferentiableOn ℂ (fun s => F s u) nonzeroFrequency := by
      by_cases hu : u ∈ uIoc 0 t
      · simp only [F,indicator_of_mem hu]
        exact (descent_generator_parameter p ell h B sig u).clm_comp (ih u)
      · simp only [F,indicator_of_not_mem hu]
        exact differentiableOn_const _
    have hA : Integrable A := by
      exact (integrable_indicator_iff measurableSet_uIoc).mpr
        (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
    have hbound (s : ℂ) (hs : s ∈ closedBall w (2*r)) (u : ℝ) : ‖F s u‖ ≤ A u := by
      by_cases hu : u ∈ uIoc 0 t
      · simp only [F,A,indicator_of_mem hu]
        have huT : u ∈ uIcc 0 t := Ioc_subset_Icc_self hu
        have htu : |u| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc huT
        have hpn := propagation_term_bound (descent_generator_continuous p ell hell hh B sig s)
          hK (hb s hs) n u huT
        have hpn' : ‖propagationTerm (descentGenerator p ell h B sig s) n u‖ ≤ (K*|t|)^n/(n.factorial:ℝ) := by
          apply hpn.trans
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htu hK) n) (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hb s hs u huT) hpn' (norm_nonneg _) hK)
      · simp only [F,A,indicator_of_not_mem hu]
        exact norm_zero.le
    have hdiff := local_integral_differentiable nonzero_frequency_open hr hball hm hd hA hbound
    have heq : (fun s => propagationTerm (descentGenerator p ell h B sig s) (n+1) t) =
        fun s => (if (0:ℝ) ≤ t then 1 else -1 : ℝ) • ∫ u, F s u := by
      funext s
      simp only [propagationTerm,intervalIntegral_eq_integral_uIoc,F]
      congr 1
      exact (MeasureTheory.integral_indicator measurableSet_uIoc).symm
    rw [heq]
    exact (hdiff.const_smul _).differentiableWithinAt

theorem descent_propagator_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B T : ℝ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1) :
    AnalyticOnNhd ℂ (fun s => propagationSeries (descentGenerator p ell h B sig s) T) nonzeroFrequency := by
  apply DifferentiableOn.analyticOnNhd _ nonzero_frequency_open
  intro w hw
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball nonzero_frequency_open hw
  obtain ⟨K,hK,hb⟩ := descent_generator_disk_bound p ell hell hh B hsig hr hball T
  have hsub : ball w r ⊆ nonzeroFrequency :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hd := Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial (K*|T|))
    (fun n => (descent_term_holomorphic p ell hell hh B hsig n T).mono hsub)
    (isOpen_ball : IsOpen (ball w r))
    (fun n s hs => propagation_term_bound (descent_generator_continuous p ell hell hh B sig s) hK
      (hb s ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hs)) n T right_mem_uIcc)
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

theorem descent_parameter_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (hh : 0 < h) (ha : RayAdmissible h B eta sig) (T : ℝ) :
    AnalyticOnNhd ℂ (fun s => descentState p ell h B eta sig s T) (dampingDomain eta sig) := by
  have hsub : dampingDomain eta sig ⊆ nonzeroFrequency := by
    intro s hs he
    simp [dampingDomain,damping,he] at hs
  have hP := (descent_propagator_holomorphic p ell hell hh B T ha.2.2.2).mono hsub
  have hF := far_parameter_holomorphic p ell hell ha 0
  have hS : DifferentiableOn ℂ (farState p ell h B eta sig) (dampingDomain eta sig) := by
    unfold farState
    apply hF.1.differentiableOn.prod
    apply hF.2.differentiableOn.div (by fun_prop)
    intro s hs
    exact neg_ne_zero.mpr (hsub hs)
  exact (hP.differentiableOn.clm_apply hS).analyticOnNhd (damping_domain_open eta sig)

end RWZ.ExteriorCollar
