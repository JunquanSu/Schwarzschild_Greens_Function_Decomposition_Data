import RWZ.SpectralContourCompletionLeftModeLimit
import RWZ.SpectralContourCompletionLeftOriginLink
import RWZ.MixedRealAxisLimit

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

/-- Actual strict LEFT mixed inversion, BOTH parities, all negative
finite positions. All positive horizon modes and the negative zero
contact are retained. No matching, pole, estimate or limit premise. -/
theorem actual_left_regionII_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : X<0) (hY : Y<0) (hd : |X-Y|<T) (hB : T < -(X+Y)) :
    Summable (fun n : ℕ=>‖horizonPhysicalMode p ell (n+1) X Y (-1) T‖) ∧
    Summable (fun n : ℕ=>‖horizonPhysicalMode p ell (n+1) X Y 1 T‖) ∧
    RetardedInverseTime.timeKernel p ell hell X Y T=
      (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y (-1) T)+
      (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y 1 T)-
      HorizonOriginDirect.sourceProduct p ell X Y/2 := by
  have hlo : X+Y<T := by linarith [abs_nonneg (X-Y)]
  obtain ⟨hsL,hsU,hL,hU⟩ := actual_left_mode_limits p ell hell T X Y hlo hB
  refine ⟨hsL,hsU,?_⟩
  let F : Filter (ℕ×ℝ) := atTop ×ˢ 𝓝[>] (0:ℝ)
  have hReal : Tendsto (fun q : ℕ×ℝ=>leftRealOutside (upperIntegrand p ell hell T X Y) q.2 (goodRadius q.1)/(2*Real.pi:ℂ))
      F (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
    apply (MixedRealAxis.actual_punctured_real_inverse_joint p ell hell 1 (by norm_num) T X Y hd).congr'
    apply Eventually.of_forall
    intro q
    simp only [MixedRealAxis.realOutside,leftRealOutside,hEdge,point,one_mul,
      Complex.ofReal_zero,zero_mul,add_zero,div_eq_mul_inv,one_div]
    ring
  have hOuter := ((actual_left_mixed_outer_vanishes p ell hell T X Y hX hY hd hB).comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) F atTop)).div_const (2*Real.pi:ℂ)
  have hLeft := hReal.add hOuter
  simp only [zero_div,add_zero] at hLeft
  have hRight := ((hL.comp (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) F atTop)).add
    (hU.comp (tendsto_fst : Tendsto (Prod.fst : ℕ×ℝ→ℕ) F atTop))).sub
    ((actual_left_mixed_origin_limit p ell hell T X Y).comp
      (tendsto_snd : Tendsto (Prod.snd : ℕ×ℝ→ℝ) F (𝓝[>] 0)))
  have heq : (fun q : ℕ×ℝ=>leftRealOutside (upperIntegrand p ell hell T X Y) q.2 (goodRadius q.1)/(2*Real.pi:ℂ)+
      leftMixedOuter p ell hell T X Y (goodRadius q.1)/(2*Real.pi:ℂ)) =ᶠ[F]
      (fun q=> (∑N∈Finset.Icc 1 q.1,horizonPhysicalMode p ell N X Y (-1) T)+
        (∑N∈Finset.Icc 1 q.1,horizonPhysicalMode p ell N X Y 1 T)-
        leftMixedOrigin p ell hell T X Y q.2/(2*Real.pi:ℂ)) := by
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ)<1/16)))] with q hε he
    have hεq : q.2<1/4 := by linarith
    have hεR : q.2<goodRadius q.1 := by unfold goodRadius;linarith [show (0:ℝ)≤(q.1:ℝ) from Nat.cast_nonneg _]
    have hh := actual_left_mixed_finite_reconstruction p ell hell T X Y q.1 hε hεq hεR
    rw [add_div] at hh
    linear_combination hh
  exact tendsto_nhds_unique hLeft (hRight.congr' heq.symm)

/-- The literal circular inner prescription has the SAME physical inverse.
Large outer circles equal the rectangular outers by the actual corner
FTC; this joint formula uses the same R_m and ONE common epsilon. -/
theorem actual_left_circular_inverse_joint (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : X<0) (hY : Y<0) (hd : |X-Y|<T) (hB : T < -(X+Y)) :
    Tendsto (fun q : ℕ×ℝ=>
      (∑N∈Finset.Icc 1 q.1,horizonPhysicalMode p ell N X Y (-1) T)+
      (∑N∈Finset.Icc 1 q.1,horizonPhysicalMode p ell N X Y 1 T)-
      SpectralContourRefinement.LeftContact.rawMixedIndentation p ell hell T X Y q.2)
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  have hlo : X+Y<T := by linarith [abs_nonneg (X-Y)]
  have hM := actual_left_mode_limits p ell hell T X Y hlo hB
  have hh := ((hM.2.2.1.comp tendsto_fst).add (hM.2.2.2.comp tendsto_fst)).sub
    ((SpectralContourRefinement.LeftContact.actual_raw_mixed_contact p ell hell T X Y).comp tendsto_snd)
  rw [←(actual_left_regionII_inverse p ell hell T X Y hX hY hd hB).2.2] at hh
  exact hh

end RWZ.SpectralContourCompletion
