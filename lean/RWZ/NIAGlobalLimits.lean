import RWZ.NIAGlobalIntegral

namespace RWZ.NIAGlobal
open Set Filter Complex MeasureTheory
open scoped Topology

theorem actual_raw_finite_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    IntegrableOn (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) (Ioc 0 b) := by
  obtain ⟨ε,hε,hi⟩ := actual_raw_IR_integrable p ell hell T X Y
  have hm := (actual_raw_locally_integrable p ell hell T X Y).integrableOn_compact_subset
    (show Icc ε b⊆Ioi 0 from fun _ hx=>hε.trans_le hx.1) isCompact_Icc
  apply (hi.union hm).mono_set
  intro v hv
  by_cases he : v≤ε
  · exact Or.inl ⟨hv.1,he⟩
  · exact Or.inr ⟨(not_le.mp he).le,hv.2⟩

theorem actual_raw_zero_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun e : ℝ=>∫v in (0:ℝ)..e,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,C,hε,hεq,hC,hCe,hc,hi,hW,hb,hz⟩ :=
    low_frequency_amplitude_actual_origin_IR p ell hell T X Y
  have h := hz.div_const (2*(Real.pi:ℂ)*I)
  simp only [zero_div] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun e=>by
    simp_rw [raw_density_origin_dictionary]
    exact (intervalIntegral.integral_div _ _).symm

/-- A genuine joint limit: no prescribed relation between the origin
cutoff and the upper cutoff. This concerns the full cut jump only. -/
theorem actual_full_NIA_joint_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : NIAHighFrequency.spatialBudget X Y<T) :
    Tendsto (fun q : ℝ×ℝ=>∫v in q.2..q.1,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)
      (atTop ×ˢ 𝓝[>] (0:ℝ))
      (𝓝 (∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T)) := by
  have hi := actual_full_NIA_integrable p ell hell hX hY hT
  have hR := (actual_full_NIA_upper_limit p ell hell hX hY hT).comp
    (tendsto_fst : Tendsto (Prod.fst : ℝ×ℝ→ℝ) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop)
  have he := (actual_raw_zero_limit p ell hell T X Y).comp
    (tendsto_snd : Tendsto (Prod.snd : ℝ×ℝ→ℝ) (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝[>] 0))
  have h := hR.sub he
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_snd.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))] with q hq he0 he1
  have h0e : IntervalIntegrable (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) volume 0 q.2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le he0.le).mpr
      (hi.mono_set (fun _ hv=>hv.1))
  have heR : IntervalIntegrable (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) volume q.2 q.1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (he1.le.trans hq)).mpr
      (hi.mono_set (fun _ hv=>he0.trans hv.1))
  exact (eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals h0e heR)).symm

/-- Strict earlier failure for an ordinary upper-cutoff integral begun
at ZERO, after actual middle-frequency and IR integrability are proved. -/
theorem actual_full_NIA_earlier_not_improper (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : T<NIAHighFrequency.spatialBudget X Y) :
    ¬∃l : ℂ,Tendsto (fun R : ℝ=>∫v in (0:ℝ)..R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)
      atTop (𝓝 l) := by
  obtain ⟨a,ha,hn⟩ := NIAHighFrequency.raw_earlier_not_improper p ell hell hX hY hT
  rintro ⟨l,hl⟩
  apply hn a le_rfl
  refine ⟨l-(∫v in (0:ℝ)..a,NIAHighFrequency.rawTimeDensity p ell hell v X Y T),?_⟩
  apply (hl.sub_const _).congr'
  filter_upwards [eventually_ge_atTop a] with R hR
  have h0a : IntervalIntegrable (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr (actual_raw_finite_integrable p ell hell T X Y ha)
  have haR : IntervalIntegrable (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) volume a R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
      ((actual_raw_finite_integrable p ell hell T X Y (ha.trans_le hR)).mono_set (fun _ hv=>⟨ha.trans hv.1,hv.2⟩))
  exact (eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals h0a haR)).symm

end RWZ.NIAGlobal
