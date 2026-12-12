import RWZ.MixedRealAxisFinite

namespace RWZ.MixedRealAxis
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- Joint large-radius and small-origin limit of the ACTUAL full real
trace. No relation is imposed between the two cutoffs. The SAME existing
canonical retarded kernel is returned. Only strict post-front time. -/
theorem actual_punctured_real_inverse_joint (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hT : |X-Y|<T) :
    Tendsto (fun q : ℕ×ℝ=> (1/(2*Real.pi:ℂ))*
      realOutside p ell hell T X Y q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  have hb := (((actual_bromwich_inverse_limit p ell hell c hc T X Y hT).comp
    good_radius_atTop).const_mul (2*Real.pi:ℂ)).comp
      (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop)
  have hL := (actual_upper_end_vanishes p ell hell (Or.inr rfl) c hc T X Y).2.comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop)
  have hR := (actual_upper_end_vanishes p ell hell (Or.inl rfl) c hc T X Y).2.comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop)
  have hA := (actual_upper_origin_arc_vanishes p ell hell T X Y).comp
    (tendsto_snd : Tendsto (Prod.snd : ℕ×ℝ→ℝ) (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝[>] 0))
  have hh := (((hb.add hL).sub hR).sub hA).const_mul (1/(2*Real.pi:ℂ))
  have hcancel : (1/(2*Real.pi:ℂ))*((2*Real.pi:ℂ)*
      RetardedInverseTime.timeKernel p ell hell X Y T)=RetardedInverseTime.timeKernel p ell hell X Y T := by
    have hn : (2*Real.pi:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [one_div,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  simp only [add_zero,sub_zero] at hh
  rw [hcancel] at hh
  apply hh.congr'
  have hn : Tendsto (fun q : ℕ×ℝ=>goodRadius q.1) (atTop ×ˢ 𝓝[>] (0:ℝ)) atTop :=
    good_radius_atTop.comp tendsto_fst
  filter_upwards [hn.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_snd.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))] with q hq he h1
  have hlt : q.2<goodRadius q.1 := h1.trans_le hq
  rw [(actual_real_outside_finite_dictionary p ell hell T X Y hc he hlt).2.2]
  simp only [Function.comp_apply,upperEnd,one_mul,neg_one_mul]

end RWZ.MixedRealAxis
