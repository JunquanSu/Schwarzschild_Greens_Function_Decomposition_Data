import RWZ.NIAHighFrequencyEarlierScaled
import RWZ.HorizonPhysicalModesBounds

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem earlier_window_as_integral (f : ℝ → ℂ) (d : ℝ) (N : ℕ) :
    earlierWindow f d N=∫ x in earlierLeft..earlierRight,earlierScale d N*f ((N:ℝ)+x) := by
  unfold earlierWindow
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left f (N:ℝ)]

theorem actual_rw_earlier_window_error (ell : ℕ) (hell : 2≤ell)
    {X Y d : ℝ} (hX : X≠0) (hY : Y≠0) (hd : 0<d) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ N : ℕ, ν0≤(N:ℝ) →
      ‖earlierWindow (fun ν => actualTimeDensity .axial ell hell ν X Y (spatialBudget X Y-d)) d N-
          (earlierMoment .axial (dominantChannel X Y) d:ℂ)‖≤
        (C*Real.exp d/Real.sqrt (N:ℝ)+Real.exp d/(Real.pi*(N:ℝ)))*(1/16) := by
  obtain ⟨νr,C,hνr,hC,hr⟩ := actual_rw_earlier_scaled_error ell hell hX hY hd
  obtain ⟨νc,hνc,hc⟩ := actual_rw_density_continuous ell hell X Y (spatialBudget X Y-d)
  refine ⟨max νr (νc+1),C,hνr.trans_le (le_max_left _ _),hC,?_⟩
  intro N hN
  have hNr : νr≤(N:ℝ) := (le_max_left _ _).trans hN
  have hNc : νc+1≤(N:ℝ) := (le_max_right _ _).trans hN
  let f := fun x : ℝ => earlierScale d N*
    actualTimeDensity .axial ell hell ((N:ℝ)+x) X Y (spatialBudget X Y-d)
  let m := fun x : ℝ => ((Real.exp (d*x)*signedCoefficient .axial (dominantChannel X Y) (2*Real.pi*x):ℝ):ℂ)
  have hmap : MapsTo (fun x : ℝ => (N:ℝ)+x) (uIcc earlierLeft earlierRight) (Ioi νc) := by
    intro x hx
    rw [uIcc_of_le (by norm_num [earlierLeft,earlierRight])] at hx
    dsimp [earlierLeft,earlierRight] at hx
    change νc<(N:ℝ)+x
    linarith [hx.1]
  have hf : IntervalIntegrable f volume earlierLeft earlierRight :=
    (continuousOn_const.mul (hc.comp (by fun_prop) hmap)).intervalIntegrable
  have hm : Continuous m := by
    apply Complex.continuous_ofReal.comp
    exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (d*x))).mul
      ((signed_coefficient_continuous .axial (dominantChannel X Y)).comp (continuous_const.mul continuous_id))
  have hiM := hm.intervalIntegrable (μ:=volume) earlierLeft earlierRight
  rw [earlier_window_as_integral,earlierMoment,←intervalIntegral.integral_ofReal,
    ←intervalIntegral.integral_sub hf hiM]
  have hb (x : ℝ) (hx : x∈uIoc earlierLeft earlierRight) :
      ‖f x-m x‖≤C*Real.exp d/Real.sqrt (N:ℝ)+Real.exp d/(Real.pi*(N:ℝ)) := by
    rw [uIoc_of_le (by norm_num [earlierLeft,earlierRight])] at hx
    have hxx : x∈Icc (0:ℝ) 1 := by
      dsimp [earlierLeft,earlierRight] at hx
      constructor <;> linarith [hx.1,hx.2]
    exact hr N hNr x hxx
  simpa only [earlierLeft,earlierRight,show |(1/8:ℝ)-1/16|=1/16 by norm_num] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

/-- NONZERO limiting moving integral of the actual full density. This is
the earlier-time Cauchy obstruction, not a pointwise amplitude statement. -/
theorem actual_rw_earlier_window_limit (ell : ℕ) (hell : 2≤ell)
    {X Y d : ℝ} (hX : X≠0) (hY : Y≠0) (hd : 0<d) :
    Tendsto (earlierWindow (fun ν => actualTimeDensity .axial ell hell ν X Y (spatialBudget X Y-d)) d)
      atTop (𝓝 (earlierMoment .axial (dominantChannel X Y) d:ℂ)) := by
  obtain ⟨ν0,C,hν0,hC,hb⟩ := actual_rw_earlier_window_error ell hell hX hY hd
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      (C*Real.exp d/Real.sqrt (N:ℝ)+Real.exp d/(Real.pi*(N:ℝ)))*(1/16)) atTop (𝓝 (0:ℝ)) := by
    have h1 : Tendsto (fun N : ℕ => C*Real.exp d/Real.sqrt (N:ℝ)) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop horizon_mode_sqrt_atTop
    have h2 : Tendsto (fun N : ℕ => (Real.exp d/Real.pi)/(N:ℝ)) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop hn
    have hh := (h1.add h2).mul_const (1/16:ℝ)
    simp only [zero_add,zero_mul] at hh
    apply hh.congr'
    filter_upwards [] with N
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [hn.eventually_ge_atTop ν0] with N hN
  exact hb N hN

end RWZ.NIAHighFrequency
