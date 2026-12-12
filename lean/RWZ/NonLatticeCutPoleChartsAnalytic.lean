import RWZ.NonLatticeCutPoleChartsBounds

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Metric MeasureTheory intervalIntegral ExteriorCollar
open NegativeRadialCharts
open scoped Topology Interval

theorem term_holomorphic (L : ℝ) (β : ℝ) (upper : Bool) :
    ∀ n t, DifferentiableOn ℂ (fun s => propagationTerm (generator L β upper s) n t) (domain upper) := by
  intro n
  induction n with
  | zero => intro t; exact differentiableOn_const _
  | succ n ih =>
    intro t w hw
    obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball (domain_open upper) hw
    obtain ⟨K,hK,hb⟩ := generator_disk_bound L β upper hball
    let F : ℂ → ℝ → (RadialState →L[ℂ] RadialState) := fun s =>
      (uIoc 0 t).indicator (fun u => (generator L β upper s u).comp
        (propagationTerm (generator L β upper s) n u))
    let D := K*((K*|t|)^n/(n.factorial:ℝ))
    let A : ℝ → ℝ := (uIoc 0 t).indicator (fun _ => D)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hm (s : ℂ) (hs : s ∈ domain upper) : AEStronglyMeasurable (F s) := by
      apply AEStronglyMeasurable.indicator _ measurableSet_uIoc
      exact ((generator_continuous L β hs).clm_comp
        (propagation_term_continuous (generator_continuous L β hs) n)).aestronglyMeasurable
    have hd (u : ℝ) : DifferentiableOn ℂ (fun s => F s u) (domain upper) := by
      by_cases hu : u ∈ uIoc 0 t
      · simp only [F,indicator_of_mem hu]
        exact (generator_parameter L β upper u).clm_comp (ih u)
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
        have hpn := propagation_term_bound (generator_continuous L β (hball hs))
          hK (fun v _ => hb s hs v) n u huT
        have hpn' : ‖propagationTerm (generator L β upper s) n u‖ ≤ (K*|t|)^n/(n.factorial:ℝ) := by
          apply hpn.trans
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htu hK) n) (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hb s hs u) hpn' (norm_nonneg _) hK)
      · simp only [F,A,indicator_of_not_mem hu]
        exact norm_zero.le
    have hdiff := local_integral_differentiable (domain_open upper) hr hball hm hd hA hbound
    have heq : (fun s => propagationTerm (generator L β upper s) (n+1) t) =
        fun s => (if (0:ℝ) ≤ t then 1 else -1 : ℝ) • ∫ u, F s u := by
      funext s
      simp only [propagationTerm,intervalIntegral_eq_integral_uIoc,F]
      congr 1
      exact (MeasureTheory.integral_indicator measurableSet_uIoc).symm
    rw [heq]
    exact (hdiff.const_smul _).differentiableWithinAt

theorem propagator_holomorphic (L : ℝ) (β : ℝ) (upper : Bool) (T : ℝ) :
    AnalyticOnNhd ℂ (fun s => propagationSeries (generator L β upper s) T) (domain upper) := by
  apply DifferentiableOn.analyticOnNhd _ (domain_open upper)
  intro w hw
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball (domain_open upper) hw
  obtain ⟨K,hK,hb⟩ := generator_disk_bound L β upper hball
  have hsub : ball w r ⊆ (domain upper) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hd := Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial (K*|T|))
    (fun n => (term_holomorphic L β upper n T).mono hsub)
    (isOpen_ball : IsOpen (ball w r))
    (fun n s hs => propagation_term_bound (generator_continuous L β (hsub hs)) hK
      (fun v _ => hb s ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hs) v) n T right_mem_uIcc)
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

end RWZ.NonLatticeCutPole.Charts
