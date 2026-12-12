import RWZ.PhysicalIncidenceProjectorAlgebra

namespace RWZ.PhysicalIncidenceProjector
open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology Interval

noncomputable def generator (p : Parity) (ell : ℕ) (h : ℝ) (s : ℂ) :=
  horizonMonodromyGenerator (Complex.I*s) (horizonMonodromyPerturbation p ell h s)

theorem generator_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (s : ℂ) : Continuous (generator p ell h s) :=
  horizon_monodromy_generator_continuous _ (horizon_monodromy_perturbation_continuous p ell hell h hh s)

theorem generator_parameter (p : Parity) (ell : ℕ) (h t : ℝ) :
    DifferentiableOn ℂ (fun s => generator p ell h s t) ExteriorCollar.nonzeroFrequency := by
  intro s hs
  change s ≠ 0 at hs
  unfold generator horizonMonodromyGenerator horizonMonodromyPerturbation
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := assumption)

theorem generator_bound (p : Parity) (ell : ℕ) (h : ℝ) (s : ℂ) (t : ℝ) :
    ‖generator p ell h s t‖ ≤ ‖s‖+‖horizonPeriodPotential p ell h t‖*‖s⁻¹‖ := by
  unfold generator horizonMonodromyGenerator
  calc
    _ ≤ ‖(Complex.I*s) • horizonMonodromySwap‖+
        ‖horizonMonodromyPerturbation p ell h s t • radialPotentialState‖ := norm_add_le _ _
    _ ≤ ‖Complex.I*s‖*1+‖horizonMonodromyPerturbation p ell h s t‖*1 := by
      rw [_root_.norm_smul (Complex.I*s) horizonMonodromySwap,
        _root_.norm_smul (horizonMonodromyPerturbation p ell h s t) radialPotentialState]
      exact add_le_add (mul_le_mul_of_nonneg_left ExteriorCollar.swap_norm (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ExteriorCollar.potential_state_norm (norm_nonneg _))
    _ = _ := by simp [horizonMonodromyPerturbation,norm_div,norm_mul,div_eq_mul_inv]

theorem generator_disk_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall w (2*r) ⊆ ExteriorCollar.nonzeroFrequency) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ closedBall w (2*r), ∀ t ∈ uIcc 0 T,
      ‖generator p ell h s t‖ ≤ K := by
  have hinv : ContinuousOn (fun s : ℂ => s⁻¹) (closedBall w (2*r)) :=
    continuousOn_id.inv₀ (fun s hs => hball hs)
  obtain ⟨M,hM,hm⟩ := ExteriorJost.compact_complex_bound (isCompact_closedBall w (2*r))
    ⟨w,mem_closedBall_self (by positivity)⟩ (fun s : ℂ => s⁻¹) hinv
  have hc := (horizon_period_potential_continuous p ell hell hh).norm
  obtain ⟨D,hD⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨‖w‖+2*r+max 0 D*M,by positivity,?_⟩
  intro s hs t ht
  have hsn : ‖s‖ ≤ ‖w‖+2*r := by
    have hd : ‖s-w‖ ≤ 2*r := by simpa only [mem_closedBall,dist_eq_norm] using hs
    have hn := norm_add_le (s-w) w
    rw [sub_add_cancel] at hn
    linarith
  have hQ : ‖horizonPeriodPotential p ell h t‖ ≤ max 0 D := (hD ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  exact (generator_bound p ell h s t).trans
    (add_le_add hsn (mul_le_mul hQ (hm s hs) (norm_nonneg _) (le_max_left _ _)))

theorem term_holomorphic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h)  :
    ∀ n t, DifferentiableOn ℂ (fun s => propagationTerm (generator p ell h s) n t) ExteriorCollar.nonzeroFrequency := by
  intro n
  induction n with
  | zero => intro t; exact differentiableOn_const _
  | succ n ih =>
    intro t w hw
    obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball ExteriorCollar.nonzero_frequency_open hw
    obtain ⟨K,hK,hb⟩ := generator_disk_bound p ell hell hh hr hball t
    let F : ℂ → ℝ → (RadialState →L[ℂ] RadialState) := fun s =>
      (uIoc 0 t).indicator (fun u => (generator p ell h s u).comp
        (propagationTerm (generator p ell h s) n u))
    let D := K*((K*|t|)^n/(n.factorial:ℝ))
    let A : ℝ → ℝ := (uIoc 0 t).indicator (fun _ => D)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hm (s : ℂ) (_hs : s ∈ ExteriorCollar.nonzeroFrequency) : AEStronglyMeasurable (F s) := by
      apply AEStronglyMeasurable.indicator _ measurableSet_uIoc
      exact ((generator_continuous p ell hell hh s).clm_comp
        (propagation_term_continuous (generator_continuous p ell hell hh s) n)).aestronglyMeasurable
    have hd (u : ℝ) : DifferentiableOn ℂ (fun s => F s u) ExteriorCollar.nonzeroFrequency := by
      by_cases hu : u ∈ uIoc 0 t
      · simp only [F,indicator_of_mem hu]
        exact (generator_parameter p ell h u).clm_comp (ih u)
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
        have hpn := propagation_term_bound (generator_continuous p ell hell hh s)
          hK (hb s hs) n u huT
        have hpn' : ‖propagationTerm (generator p ell h s) n u‖ ≤ (K*|t|)^n/(n.factorial:ℝ) := by
          apply hpn.trans
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htu hK) n) (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hb s hs u huT) hpn' (norm_nonneg _) hK)
      · simp only [F,A,indicator_of_not_mem hu]
        exact norm_zero.le
    have hdiff := ExteriorCollar.local_integral_differentiable ExteriorCollar.nonzero_frequency_open hr hball hm hd hA hbound
    have heq : (fun s => propagationTerm (generator p ell h s) (n+1) t) =
        fun s => (if (0:ℝ) ≤ t then 1 else -1 : ℝ) • ∫ u, F s u := by
      funext s
      simp only [propagationTerm,intervalIntegral_eq_integral_uIoc,F]
      congr 1
      exact (MeasureTheory.integral_indicator measurableSet_uIoc).symm
    rw [heq]
    exact (hdiff.const_smul _).differentiableWithinAt

theorem propagator_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (T : ℝ) :
    AnalyticOnNhd ℂ (fun s => propagationSeries (generator p ell h s) T) ExteriorCollar.nonzeroFrequency := by
  apply DifferentiableOn.analyticOnNhd _ ExteriorCollar.nonzero_frequency_open
  intro w hw
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball ExteriorCollar.nonzero_frequency_open hw
  obtain ⟨K,hK,hb⟩ := generator_disk_bound p ell hell hh hr hball T
  have hsub : ball w r ⊆ ExteriorCollar.nonzeroFrequency :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hd := Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial (K*|T|))
    (fun n => (term_holomorphic p ell hell hh n T).mono hsub)
    (isOpen_ball : IsOpen (ball w r))
    (fun n s hs => propagation_term_bound (generator_continuous p ell hell hh s) hK
      (hb s ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hs)) n T right_mem_uIcc)
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

/-- Actual period operator, including parameters at which the Floquet
multipliers coincide. Only s=0 is excluded, with fixed positive h. -/
theorem monodromy_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) :
    AnalyticOnNhd ℂ (horizonMonodromyOperator p ell h) ExteriorCollar.nonzeroFrequency :=
  propagator_analytic p ell hell hh (2*Real.pi)

end RWZ.PhysicalIncidenceProjector

#print axioms RWZ.PhysicalIncidenceProjector.monodromy_analytic
