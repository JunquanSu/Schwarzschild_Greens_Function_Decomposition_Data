import RWZ.SpectralContourCompletionFullLate

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- The same actual FullLate sequence, with the epsilon convergence also
exposed for stable low-prefix matching. This reuses the SAME constructed
finite physical data; it does not assume an arbitrary residue limit. -/
theorem actual_full_late_residue_sequence (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c),
      (∀n : ℕ,(P n).R=goodRadius (N+n)) ∧
      Tendsto (fun n : ℕ=>(P n).ε) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>actualOrdinarySpectralSum (P n) p T X Y) atTop
        (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T-
          (∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T)-
          actualASSpectralTerm p ell T X Y)) := by
  obtain ⟨N,P,η,Q,G,hgeom,heps,hfinite,hB,hO,hcut⟩ :=
    actual_full_late_contour_data p ell hell c hc T X Y hX hY hT
  obtain ⟨ρ,C,hρ,hC,hbound⟩ := actual_full_named_origin_bound p ell hell T X Y
  have hsum (n : ℕ) : (P n).ε+(Q n).h≤2*(P n).ε := by
    have hh := (Q n).h_lt.trans_le (hgeom n).2.2
    linarith
  have hOrigin : Tendsto (fun n : ℕ=>namedOriginCycle (P n) (Q n).n p T X Y) atTop (𝓝 0) := by
    have hsmall : ∀ᶠ n : ℕ in atTop,(P n).ε+2*(Q n).h<ρ := by
      filter_upwards [heps.eventually (eventually_lt_nhds (by positivity : (0:ℝ)<ρ/3))] with n hn
      have hh := (Q n).h_lt.trans_le (hgeom n).2.2
      linarith
    have hmajor : Tendsto (fun n : ℕ=>(2*C)*(P n).ε) atTop (𝓝 0) := by
      simpa only [mul_zero] using heps.const_mul (2*C)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ hmajor
    filter_upwards [hsmall] with n hn
    exact (hbound (P n) (Q n) hn).trans ((mul_le_mul_of_nonneg_left (hsum n) hC.le).trans_eq (by ring))
  have hlim := ((hB.sub hcut).sub_const (actualASSpectralTerm p ell T X Y)).add
    ((hO.add hOrigin).div_const (2*Real.pi:ℂ))
  have heq := hlim.congr' (Eventually.of_forall (fun n : ℕ=>
    (actual_finite_residue_solve hc (G n) p T X Y (hfinite n)).symm))
  refine ⟨N,P,fun n=>(hgeom n).1,heps,?_⟩
  simpa only [zero_add,zero_div,add_zero] using heq

end RWZ.SpectralContourCompletion
