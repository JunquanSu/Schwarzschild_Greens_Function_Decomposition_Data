import RWZ.SpectralContourRefinementRightMixedOuterLimits
import RWZ.MixedRealAxisLimit

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- Literal physical trace dictionary; the inverse kernel is not
replaced by a split transform or a different retarded prescription. -/
theorem actual_real_outside_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε R : ℝ) :
    puncturedReal p ell hell T X Y ε R=MixedRealAxis.realOutside p ell hell T X Y ε R := rfl

/-- Actual RIGHT mixed inverse with ONE common epsilon for the PIA,
DIRECT NIA and all rectangular inner edges. Large radius and small
origin cutoff are INDEPENDENT. All component Cauchy/connection/outer
bounds are proved internally. This returns the SAME canonical retarded
kernel on the strict interval |X-Y|<T<X+Y. No separate singular cut or
indentation limit is assigned, and no circular-shape identity is claimed. -/
theorem actual_right_mixed_common_epsilon_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) {T X Y : ℝ} (hX : 0<X) (hY : 0<Y)
    (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (fun q : ℕ×ℝ=>commonFinite p ell hell T X Y q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  have hr := MixedRealAxis.actual_punctured_real_inverse_joint p ell hell c hc T X Y hd
  have ho := ((actual_mixed_outer_vanishes p ell hell hX hY hd hS).comp
    good_radius_atTop).comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop)
  have hh := hr.add (ho.const_mul (1/(2*Real.pi:ℂ)))
  simp only [mul_zero,add_zero] at hh
  apply hh.congr'
  have hn : Tendsto (fun q : ℕ×ℝ=>goodRadius q.1) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop :=
    good_radius_atTop.comp tendsto_fst
  filter_upwards [hn.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_snd.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))] with q hq he h1
  have hlt : q.2<goodRadius q.1 := h1.trans_le hq
  rw [actual_common_finite_reconstruction p ell hell hX hY T he hlt,
    actual_real_outside_dictionary]
  simp only [Function.comp_apply]
  ring

end RWZ.SpectralContourRefinement.RightMixed
