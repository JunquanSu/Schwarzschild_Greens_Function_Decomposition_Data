import RWZ.LambertLaurent

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

noncomputable def laurentWeight (z : ℂ) : ℝ := ‖1-z‖*Real.sqrt ‖1-z‖

private theorem compact_bound_of_tip_bound (f : ℂ → ℝ) (C : ℝ)
    (hf : ContinuousOn f (Metric.closedBall (0:ℂ) 1\{1}))
    (htip : ∀ᶠ z in 𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ), f z ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖z‖ ≤ 1 → f z ≤ M := by
  obtain ⟨δ,hδ,hlocal⟩ := Metric.mem_nhdsWithin_iff.mp htip
  let K := Metric.closedBall (0:ℂ) 1\Metric.ball (1:ℂ) δ
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 1).diff isOpen_ball
  have hsub : K ⊆ Metric.closedBall (0:ℂ) 1\{1} := by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro hz1
    have he : z = 1 := mem_singleton_iff.mp hz1
    apply hz.2
    rw [he]
    exact mem_ball_self hδ
  obtain ⟨M,hM⟩ := hK.bddAbove_image (hf.mono hsub)
  refine ⟨max 0 (max C M),le_max_left _ _,?_⟩
  intro z hz
  have hzd : z ∈ Metric.closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hz
  by_cases hin : z ∈ Metric.ball (1:ℂ) δ
  · exact (hlocal ⟨hin,hzd⟩).trans ((le_max_left C M).trans (le_max_right 0 (max C M)))
  · exact (hM ⟨z,⟨hzd,hin⟩,rfl⟩).trans ((le_max_right C M).trans (le_max_right 0 (max C M)))

private theorem counterterm_continuous (α : ℂ) :
    ContinuousOn (fun z : ℂ => α*z/(1-z)^2) (Metric.closedBall (0:ℂ) 1\{1}) := by
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    exact pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (by simpa only [mem_singleton_iff] using hz.2)))

theorem closed_rw_remainder_continuous (L : ℝ) :
    ContinuousOn (closedRWRemainder L) (Metric.closedBall (0:ℂ) 1\{1}) :=
  (closed_complex_rw_continuous L).sub (counterterm_continuous (3/4))

theorem closed_zerilli_remainder_continuous {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (closedZerilliRemainder lam) (Metric.closedBall (0:ℂ) 1\{1}) :=
  (closed_complex_zerilli_continuous hlam).sub (counterterm_continuous (-1/4))

/-- Full global weighted RW coefficient-function bound. The physical branch,
local principal cancellation and compact exterior region are all proved. -/
theorem closed_rw_global_weighted_bound (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖z‖ ≤ 1 →
      ‖1-z‖*Real.sqrt ‖1-z‖*‖closedRWRemainder L z‖ ≤ M := by
  have hw : Continuous laurentWeight := by unfold laurentWeight; fun_prop
  have hc := hw.continuousOn.mul (closed_rw_remainder_continuous L).norm
  apply compact_bound_of_tip_bound (fun z => laurentWeight z*‖closedRWRemainder L z‖)
    (|L+3|+|L|+123) hc
  have hn : Tendsto (fun z => ‖closedComplexRho z‖) (𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 0) := by
    simpa only [norm_zero] using closed_complex_rho_critical_limit.norm
  have hs := hn.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [hs,self_mem_nhdsWithin] with z hz hzd
  by_cases hz1 : z = 1
  · subst z
    simp only [laurentWeight,sub_self,norm_zero,zero_mul]
    positivity
  · exact closed_rw_weighted_local L z
      (by simpa only [mem_closedBall,dist_zero_right] using hzd) hz1 hz.le

/-- Full global weighted polar coefficient-function bound, including the
physical closed-disk pole exclusion and the -1/4 principal coefficient. -/
theorem closed_zerilli_global_weighted_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖z‖ ≤ 1 →
      ‖1-z‖*Real.sqrt ‖1-z‖*‖closedZerilliRemainder lam z‖ ≤ M := by
  have hw : Continuous laurentWeight := by unfold laurentWeight; fun_prop
  have hc := hw.continuousOn.mul (closed_zerilli_remainder_continuous hlam).norm
  apply compact_bound_of_tip_bound (fun z => laurentWeight z*‖closedZerilliRemainder lam z‖)
    (zerilliClearedConstant lam+41) hc
  have hn : Tendsto (fun z => ‖closedComplexRho z‖) (𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 0) := by
    simpa only [norm_zero] using closed_complex_rho_critical_limit.norm
  have hs := hn.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [hs,self_mem_nhdsWithin] with z hz hzd
  by_cases hz1 : z = 1
  · subst z
    simp only [laurentWeight,sub_self,norm_zero,zero_mul]
    unfold zerilliClearedConstant
    positivity
  · exact closed_zerilli_weighted_local hlam z
      (by simpa only [mem_closedBall,dist_zero_right] using hzd) hz1 hz.le

noncomputable def physicalRWRemainder (L : ℝ) (z : ℂ) : ℂ :=
  physicalComplexRW L z-(3/4:ℂ)*z/(1-z)^2
noncomputable def physicalZerilliRemainder (lam : ℝ) (z : ℂ) : ℂ :=
  physicalComplexZerilli lam z-(-1/4:ℂ)*z/(1-z)^2

theorem physical_rw_global_weighted_bound (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖z‖ < 1 →
      ‖1-z‖*Real.sqrt ‖1-z‖*‖physicalRWRemainder L z‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := closed_rw_global_weighted_bound L
  refine ⟨M,hM,?_⟩
  intro z hz
  have h := hb z hz.le
  simpa only [closedRWRemainder,physicalRWRemainder,closed_complex_rw_eq_open L z hz] using h

theorem physical_zerilli_global_weighted_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖z‖ < 1 →
      ‖1-z‖*Real.sqrt ‖1-z‖*‖physicalZerilliRemainder lam z‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := closed_zerilli_global_weighted_bound hlam
  refine ⟨M,hM,?_⟩
  intro z hz
  have h := hb z hz.le
  simpa only [closedZerilliRemainder,physicalZerilliRemainder,closed_complex_zerilli_eq_open lam z hz] using h

private theorem counterterm_analytic (α : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => α*z/(1-z)^2) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hz1 : z ≠ 1 := by
    intro he
    rw [he] at hz
    norm_num at hz
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · exact pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hz1))

theorem physical_rw_remainder_analytic (L : ℝ) :
    AnalyticOnNhd ℂ (physicalRWRemainder L) (Metric.ball (0:ℂ) 1) :=
  (physical_complex_rw_analytic L).sub (counterterm_analytic (3/4))

theorem physical_zerilli_remainder_analytic {lam : ℝ} (hlam : 0 < lam) :
    AnalyticOnNhd ℂ (physicalZerilliRemainder lam) (Metric.ball (0:ℂ) 1) :=
  (physical_complex_zerilli_analytic hlam).sub (counterterm_analytic (-1/4))
end RWZ
