import RWZ.SpectralContourCompletionFullCircleData

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

theorem actual_full_circular_residue_sequence (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c),
      (∀n,(P n).R=goodRadius (N+n)) ∧
      Tendsto (fun n=>(P n).ε) atTop (𝓝 0) ∧
      Tendsto (fun n=>actualOrdinarySpectralSum (P n) p T X Y) atTop
        (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T-
          (∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T)-
          actualASSpectralTerm p ell T X Y)) := by
  obtain ⟨N,P,η,Q,G,hgeom,heps,hfinite,hCorr,hOuter,hcut,hB⟩ :=
    actual_full_circular_contour_data p ell hell c hc T X Y hX hY hT
  have hInner := (low_frequency_amplitude_actual_full_origin_arcs p ell hell T X Y).2.2.1.comp heps
  have hlim := ((hB.sub hcut).sub_const (actualASSpectralTerm p ell T X Y)).add
    (((hOuter.add hInner).add hCorr).div_const (2*Real.pi:ℂ))
  simp only [add_zero,zero_div] at hlim
  refine ⟨N,P,hgeom,heps.mono_right nhdsWithin_le_nhds,?_⟩
  apply hlim.congr'
  filter_upwards [hfinite] with n hn
  change finiteBromwich p ell hell c hc (P n).R T X Y-
    (∫v in (P n).ε..(P n).R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)-
    actualASSpectralTerm p ell T X Y+
    (fullCircularOuter p ell hell (N+n) c T X Y+
      lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y (P n).ε+
      fullCircleCorrection (G n) p T X Y)/(2*Real.pi:ℂ)=
    actualOrdinarySpectralSum (P n) p T X Y
  rw [←actual_AS_weighted_source_dictionary]
  unfold actualOrdinarySpectralSum
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination hn

end RWZ.SpectralContourCompletion
