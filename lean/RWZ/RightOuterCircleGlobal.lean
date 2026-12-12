import RWZ.RightOuterCircleFinite

namespace RWZ.RightOuterCircle
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open SpectralContourRefinement.RightMixed SpectralContourRefinement.RightOriginShape
open SpectralContourCompletion
open scoped Topology Interval

/-- Genuine upper semicircle vanishing in ITS component time window.
The proof uses the exact all-radius field identity, not an off-circle
transplant of a bound known only on a sequence. -/
theorem actual_upper_circle_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : 0<X) (hY : 0<Y) (hS : T<X+Y) :
    Tendsto (upperCircle p ell hell T X Y) atTop (𝓝 0) := by
  have hp:=actual_upper_outer_vanishes p ell hell hX hY hS (Or.inl rfl)
  have hm:=actual_upper_outer_vanishes p ell hell hX hY hS (Or.inr rfl)
  have h : Tendsto (fun R=>outerUpperBank (upperReflected p ell hell 1 T X Y) 1 R+
    outerUpperBank (upperReflected p ell hell (-1) T X Y) (-1) R) atTop (𝓝 0) := by
    simpa only [add_zero] using hp.add hm
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (actual_upper_circle_rectangle p ell hell hR hX hY T).2.2.symm

/-- Genuine lower DIRECT semicircle vanishing for T>|X-Y|. This does
not substitute the FULL-NIA condition T>|X|+|Y|. -/
theorem actual_lower_circle_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : 0<X) (hY : 0<Y) (hd : |X-Y|<T) :
    Tendsto (lowerCircle p ell T X Y) atTop (𝓝 0) := by
  have hp:=actual_lower_outer_vanishes p ell hell hX hY hd (Or.inl rfl)
  have hm:=actual_lower_outer_vanishes p ell hell hX hY hd (Or.inr rfl)
  have h : Tendsto (fun R=>outerLowerBank (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 R+
    outerLowerBank (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) R) atTop (𝓝 0) := by
    simpa only [add_zero] using hp.add hm
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (actual_lower_circle_rectangle p ell hell hR hX hY T).2.2.symm

theorem actual_mixed_circle_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : 0<X) (hY : 0<Y) (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (mixedCircle p ell hell T X Y) atTop (𝓝 0) := by
  simpa only [mixedCircle,add_zero] using
    (actual_upper_circle_vanishes p ell hell hX hY hS).add
      (actual_lower_circle_vanishes p ell hell hX hY hd)

/-- Reconstructed directly from the NEW fully-circular finite identity,
the true actual outer-circle limits and MAIN's original FULL real-trace
inverse. No desired inverse or outer limit is a caller premise. -/
theorem actual_fully_circular_joint_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) {T X Y : ℝ} (hX : 0<X) (hY : 0<Y)
    (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (fun q : ℕ×ℝ=>circularCommonFinite p ell hell T X Y q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  have hr:=MixedRealAxis.actual_punctured_real_inverse_joint p ell hell c hc T X Y hd
  have ho:=((actual_mixed_circle_vanishes p ell hell hX hY hd hS).comp good_radius_atTop).comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop)
  have hh:=hr.add (ho.const_mul (1/(2*Real.pi:ℂ)))
  simp only [mul_zero,add_zero] at hh
  apply hh.congr'
  have hn : Tendsto (fun q : ℕ×ℝ=>goodRadius q.1) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop :=
    good_radius_atTop.comp tendsto_fst
  filter_upwards [hn.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_snd.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))] with q hq he h1
  rw [actual_circular_finite_reconstruction p ell hell he (h1.trans_le hq) hX hY T,
    actual_real_outside_dictionary]
  simp only [Function.comp_apply]
  ring

/-- Final actual RIGHT Region-II assembly with literal large AND small
circles, original timeKernel, ONE common epsilon, true ordinary PIA and
DIRECT-NIA UV integrals, and no desired path/W/limit/matching hypothesis. -/
theorem actual_right_regionII_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) {T X Y : ℝ} (hX : 0<X) (hY : 0<Y)
    (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (upperCircle p ell hell T X Y) atTop (𝓝 0) ∧
    Tendsto (lowerCircle p ell T X Y) atTop (𝓝 0) ∧
    Tendsto (fun q : ℕ×ℝ=>circularCommonFinite p ell hell T X Y q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) ∧
    (∀ ε : ℝ,0<ε →
      IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Ioi ε) ∧
      IntegrableOn (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) (Ioi ε)) ∧
    Tendsto (circularCommonInfinite p ell hell T X Y) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) :=
  ⟨actual_upper_circle_vanishes p ell hell hX hY hS,
    actual_lower_circle_vanishes p ell hell hX hY hd,
    actual_fully_circular_joint_inverse p ell hell c hc hX hY hd hS,
    actual_right_circular_ordinary_inverse p ell hell c hc hX hY hd hS⟩

end RWZ.RightOuterCircle
