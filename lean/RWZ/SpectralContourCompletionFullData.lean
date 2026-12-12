import RWZ.SpectralContourCompletionAxisFinite

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- Actual finite geometry and three independently proved strict limits
on ONE family. The remaining origin limit is supplied by its separate
physical bound, not assumed here as a desired convergence premise. -/
theorem actual_full_late_contour_data (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c) (η : ℕ→ℝ)
      (Q : ∀n : ℕ,Refinement (P n) (η n)) (G : ∀n : ℕ,OriginGridBlock (Q n)),
      (∀n : ℕ,(P n).R=goodRadius (N+n) ∧ 0<η n ∧ η n≤(P n).ε) ∧
      Tendsto (fun n : ℕ => (P n).ε) atTop (𝓝 0) ∧
      (∀n : ℕ,(2*Real.pi:ℂ)*finiteBromwich p ell hell c hc (P n).R T X Y+
        outerBoundary ell hell (P n) p T X Y+namedOriginCycle (P n) (Q n).n p T X Y+
        (2*Real.pi:ℂ)*I*ordinaryResidueSum (P n) p T X Y+
        (2*Real.pi:ℂ)*I*actualASWeightedCoefficient p ell T X Y-
        (2*Real.pi:ℂ)*(∫v in -yFine (P n) (Q n).n (G n).bottom..(P n).R,
          NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0) ∧
      Tendsto (fun n : ℕ => finiteBromwich p ell hell c hc (P n).R T X Y) atTop
        (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) ∧
      Tendsto (fun n : ℕ => outerBoundary ell hell (P n) p T X Y) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫v in -yFine (P n) (Q n).n (G n).bottom..(P n).R,
        NIAHighFrequency.rawTimeDensity p ell hell v X Y T) atTop
        (𝓝 (∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T)) := by
  classical
  obtain ⟨N,P,hP,hjoint,hlimits⟩ := actual_late_inverse_contour_family ell hell c hc
  have hchoice (n : ℕ) := actual_full_finite_residue_assembly hc (P n) (hP n).2.2 p T X Y
  choose η Q G hη hηeps hfinite using hchoice
  have heps : Tendsto (fun n : ℕ => (P n).ε) atTop (𝓝 0) :=
    (tendsto_snd.comp hjoint).mono_right nhdsWithin_le_nhds
  have hcutpos (n : ℕ) : 0< -yFine (P n) (Q n).n (G n).bottom :=
    (actual_origin_bottom_cutoff (G n)).2.2.1
  have hcutsmall (n : ℕ) : -yFine (P n) (Q n).n (G n).bottom≤2*(P n).ε := by
    have hb := (actual_origin_bottom_cutoff (G n)).2.2.2.2.1
    have hh := (Q n).h_lt.trans_le (hηeps n)
    linarith
  have he : Tendsto (fun n : ℕ => -yFine (P n) (Q n).n (G n).bottom) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hcutpos n).le) hcutsmall
    simpa only [mul_zero] using heps.const_mul 2
  have he' : Tendsto (fun n : ℕ => -yFine (P n) (Q n).n (G n).bottom) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.2 ⟨he,tendsto_principal.2 (Eventually.of_forall hcutpos)⟩
  have hR : Tendsto (fun n : ℕ => (P n).R) atTop atTop := tendsto_fst.comp hjoint
  have hcut := (NIAGlobal.actual_full_NIA_joint_limit p ell hell hX hY
    (show NIAHighFrequency.spatialBudget X Y<T from hT)).comp (hR.prodMk he')
  exact ⟨N,P,η,Q,G,fun n => ⟨(hP n).1,hη n,hηeps n⟩,heps,hfinite,
    (hlimits p T X Y hT).1,(hlimits p T X Y hT).2,hcut⟩

end RWZ.SpectralContourCompletion
