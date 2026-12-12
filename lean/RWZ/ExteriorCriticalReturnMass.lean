import RWZ.ExteriorCriticalReturnPotential

namespace RWZ
open Real Complex Set MeasureTheory
open scoped Topology

noncomputable def exteriorCriticalReturnDensity (ell : ℕ) (h y : ℝ) : ℝ :=
  ‖exteriorPotential .axial ell (exteriorCriticalTailPoint h y)‖

theorem exterior_critical_return_density_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) : Continuous (exteriorCriticalReturnDensity ell h) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hX : exteriorCriticalTailPoint h y ∈ exteriorAnalyticDomain := by
    left
    change 0 < (exteriorCriticalTailPoint h y).re
    simpa only [exterior_critical_tail_point_re] using hh
  have hc := (exterior_potential_analytic .axial ell hell _ hX).continuousAt
  exact (hc.comp (by unfold exteriorCriticalTailPoint; fun_prop)).norm

theorem exterior_critical_return_model_integral {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ Real.pi) (K : ℝ) :
    IntervalIntegrable (fun y : ℝ => K/(Real.pi-y)^2) volume 0 (Real.pi-δ) ∧
    (∫ y in (0:ℝ)..(Real.pi-δ), K/(Real.pi-y)^2) = K/δ-K/Real.pi := by
  have hT : (0:ℝ) ≤ Real.pi-δ := sub_nonneg.mpr hδπ
  have hn (y : ℝ) (hy : y ∈ Icc 0 (Real.pi-δ)) : Real.pi-y ≠ 0 := by
    have hp : 0 < Real.pi-y := by linarith [hy.2]
    exact hp.ne'
  have hc : ContinuousOn (fun y : ℝ => K/(Real.pi-y)^2) (Icc 0 (Real.pi-δ)) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun y hy => pow_ne_zero 2 (hn y hy))
  have hi : IntervalIntegrable (fun y : ℝ => K/(Real.pi-y)^2) volume 0 (Real.pi-δ) :=
    hc.intervalIntegrable_of_Icc hT
  refine ⟨hi,?_⟩
  have hd (y : ℝ) (hy : y ∈ uIcc 0 (Real.pi-δ)) :
      HasDerivAt (fun u : ℝ => K/(Real.pi-u)) (K/(Real.pi-y)^2) y := by
    rw [uIcc_of_le hT] at hy
    convert (hasDerivAt_const y K).div
      ((hasDerivAt_const y Real.pi).sub (hasDerivAt_id y)) (hn y hy) using 1
    simp only [id_eq]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [sub_sub_cancel,sub_zero] using he

/-- The actual whole lower-leg mass is derived from the actual principal
inverse. This does not assume any physical connection or return-state error. -/
theorem exterior_critical_return_actual_integral (ell : ℕ) (hell : 2 ≤ ell)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    IntervalIntegrable (exteriorCriticalReturnDensity ell h) volume 0 (Real.pi-δ) ∧
    (∫ y in (0:ℝ)..(Real.pi-δ), exteriorCriticalReturnDensity ell h y) ≤
      exteriorCriticalReturnConstant ell/δ := by
  have hT : (0:ℝ) ≤ Real.pi-δ := sub_nonneg.mpr hδπ
  have hi : IntervalIntegrable (exteriorCriticalReturnDensity ell h) volume 0 (Real.pi-δ) :=
    (exterior_critical_return_density_continuous ell hell hh).intervalIntegrable 0 (Real.pi-δ)
  obtain ⟨hm,he⟩ := exterior_critical_return_model_integral hδ hδπ (exteriorCriticalReturnConstant ell)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y in (0:ℝ)..(Real.pi-δ), exteriorCriticalReturnConstant ell/(Real.pi-y)^2 := by
      apply intervalIntegral.integral_mono_on hT hi hm
      intro y hy
      exact exterior_critical_return_actual_bound ell hh hy.1 (by linarith [hy.2])
    _ = exteriorCriticalReturnConstant ell/δ-exteriorCriticalReturnConstant ell/Real.pi := he
    _ ≤ exteriorCriticalReturnConstant ell/δ := by
      have hp : 0 ≤ exteriorCriticalReturnConstant ell/Real.pi :=
        div_nonneg (exterior_critical_return_constant_positive ell).le Real.pi_pos.le
      linarith

end RWZ
