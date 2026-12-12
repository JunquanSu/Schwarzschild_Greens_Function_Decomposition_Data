import RWZ.PhysicalFrobeniusPropagationRadial

namespace RWZ
open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology Interval
set_option maxHeartbeats 1000000

theorem radial_generator_uniform_bound {V : ℝ → ℝ} (hV : Continuous V) (a T : ℝ) (w : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ closedBall w 2, ∀ u ∈ uIcc 0 T,
      ‖radialStateGenerator V a s u‖ ≤ K := by
  have hc : Continuous (fun u => |V (a+u)|) := by fun_prop
  obtain ⟨B,hB⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨1+(‖w‖+2)^2+max 0 B,by positivity,?_⟩
  intro s hs u hu
  have hsn : ‖s‖ ≤ ‖w‖+2 := by
    calc
      _ = ‖(s-w)+w‖ := by congr 1; ring
      _ ≤ ‖s-w‖+‖w‖ := norm_add_le _ _
      _ ≤ _ := by have hh := mem_closedBall.mp hs; rw [dist_eq_norm] at hh; linarith
  apply (radial_state_generator_bound V a s u).trans
  have hp := pow_le_pow_left₀ (norm_nonneg s) hsn 2
  have hv := (hB ⟨u,hu,rfl⟩).trans (le_max_right 0 B)
  linarith

/-- Each ordered operator integral is entire in frequency; its holomorphy
is derived under the actual finite integral, not assumed for the propagator. -/
theorem radial_propagation_term_entire {V : ℝ → ℝ} (hV : Continuous V) (a : ℝ) :
    ∀ n t, Differentiable ℂ (fun s => propagationTerm (radialStateGenerator V a s) n t) := by
  intro n
  induction n with
  | zero => intro t; exact differentiable_const _
  | succ n ih =>
    intro t w
    obtain ⟨K,hK,hb⟩ := radial_generator_uniform_bound hV a t w
    let F : ℂ → ℝ → (RadialState →L[ℂ] RadialState) := fun s =>
      (uIoc 0 t).indicator (fun u => (radialStateGenerator V a s u).comp
        (propagationTerm (radialStateGenerator V a s) n u))
    let D := K*((K*|t|)^n/(n.factorial:ℝ))
    let B : ℝ → ℝ := (uIoc 0 t).indicator (fun _ => D)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hm (s : ℂ) : AEStronglyMeasurable (F s) := by
      apply AEStronglyMeasurable.indicator _ measurableSet_uIoc
      exact ((radial_state_generator_continuous hV a s).clm_comp
        (propagation_term_continuous (radial_state_generator_continuous hV a s) n)).aestronglyMeasurable
    have hd (u : ℝ) : Differentiable ℂ (fun s => F s u) := by
      by_cases hu : u ∈ uIoc 0 t
      · simp only [F,indicator_of_mem hu]
        exact (radial_state_generator_analytic V a u).clm_comp (ih u)
      · simp only [F,indicator_of_not_mem hu]
        exact differentiable_const _
    have hB : Integrable B := by
      exact (integrable_indicator_iff measurableSet_uIoc).mpr
        (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
    have hbound (s : ℂ) (hs : s ∈ closedBall w (2*(1:ℝ))) (u : ℝ) : ‖F s u‖ ≤ B u := by
      by_cases hu : u ∈ uIoc 0 t
      · simp only [F,B,indicator_of_mem hu]
        have huT : u ∈ uIcc 0 t := Ioc_subset_Icc_self hu
        have htu : |u| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc huT
        have hpn := propagation_term_bound (radial_state_generator_continuous hV a s) hK
          (hb s (by simpa using hs)) n u huT
        have hpn' : ‖propagationTerm (radialStateGenerator V a s) n u‖ ≤ (K*|t|)^n/(n.factorial:ℝ) := by
          apply hpn.trans
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htu hK) n) (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hb s (by simpa using hs) u huT) hpn' (norm_nonneg _) hK)
      · simp only [F,B,indicator_of_not_mem hu]
        exact norm_zero.le
    have hdiff := propagation_integral_differentiable (by norm_num : (0:ℝ)<1) hm hd hB hbound
    have heq : (fun s => propagationTerm (radialStateGenerator V a s) (n+1) t) =
        fun s => (if (0:ℝ) ≤ t then 1 else -1 : ℝ) • ∫ u, F s u := by
      funext s
      simp only [propagationTerm,intervalIntegral_eq_integral_uIoc,F]
      congr 1
      exact (MeasureTheory.integral_indicator measurableSet_uIoc).symm
    rw [heq]
    exact hdiff.const_smul _

/-- Local uniform factorial convergence proves the finite-interval operator
entire in frequency on the whole plane. -/
theorem physical_radial_propagator_entire {V : ℝ → ℝ} (hV : Continuous V) (a X : ℝ) :
    Differentiable ℂ (fun s => physicalRadialPropagator V s a X) := by
  intro w
  obtain ⟨K,hK,hb⟩ := radial_generator_uniform_bound hV a (X-a) w
  have hg := Real.summable_pow_div_factorial (K*|X-a|)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (fun n => (radial_propagation_term_entire hV a n (X-a)).differentiableOn)
    (isOpen_ball : IsOpen (ball w (1:ℝ)))
    (fun n s hs => propagation_term_bound (radial_state_generator_continuous hV a s) hK
      (hb s (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) (ball_subset_closedBall hs)))
      n (X-a) right_mem_uIcc)
  exact hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))

end RWZ
