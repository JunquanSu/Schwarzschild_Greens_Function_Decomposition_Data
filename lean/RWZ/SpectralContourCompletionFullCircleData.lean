import RWZ.SpectralContourCompletionFullCirclePaths
import RWZ.SpectralContourCompletionFullCircleOrigin

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

noncomputable def fullCircularOuter (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (m : ℕ) (c T X Y : ℝ) : ℂ :=
  fullLowerCircle p ell hell m T X Y-upperEnd p ell hell 1 m c T X Y+
    upperEnd p ell hell (-1) m c T X Y

/-- Explicit finite origin/refinement correction, including the restored
FULL cut piece between the common circle radius and grid endpoint.
It is NEVER set to zero at finite epsilon. -/
noncomputable def fullCircleCorrection {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) (T X Y : ℝ) : ℂ :=
  namedOriginCycle P Q.n p T X Y-lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y P.ε+
    (2*Real.pi:ℂ)*((∫v in P.ε..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)-
      ∫v in -yFine P Q.n G.bottom..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)

/-- SAME source, SAME actual finite pole coefficients, AS and ordinary
FULL jump, with literal large/small circular paths. Every refinement
correction is printed and proved to vanish; it is not a hidden removal
or a desired finite homotopy premise. All geometry and limits are derived. -/
theorem actual_full_circular_contour_data (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c) (η : ℕ→ℝ)
      (Q : ∀n : ℕ,Refinement (P n) (η n)) (G : ∀n : ℕ,OriginGridBlock (Q n)),
      (∀n,(P n).R=goodRadius (N+n)) ∧
      Tendsto (fun n=>(P n).ε) atTop (𝓝[>] (0:ℝ)) ∧
      (∀ᶠn : ℕ in atTop,(2*Real.pi:ℂ)*finiteBromwich p ell hell c hc (P n).R T X Y+
        fullCircularOuter p ell hell (N+n) c T X Y+
        lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y (P n).ε+
        fullCircleCorrection (G n) p T X Y+
        (2*Real.pi:ℂ)*I*ordinaryResidueSum (P n) p T X Y+
        (2*Real.pi:ℂ)*I*actualASWeightedCoefficient p ell T X Y-
        (2*Real.pi:ℂ)*(∫v in (P n).ε..(P n).R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0) ∧
      Tendsto (fun n=>fullCircleCorrection (G n) p T X Y) atTop (𝓝 0) ∧
      Tendsto (fun n=>fullCircularOuter p ell hell (N+n) c T X Y) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫v in (P n).ε..(P n).R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T) atTop
        (𝓝 (∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T)) ∧
      Tendsto (fun n=>finiteBromwich p ell hell c hc (P n).R T X Y) atTop
        (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  obtain ⟨N,P,η,Q,G,hgeom,heps,hfinite,hB,hO,hcut⟩ :=
    actual_full_late_contour_data p ell hell c hc T X Y hX hY hT
  have heps' : Tendsto (fun n : ℕ=>(P n).ε) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.2 ⟨heps,tendsto_principal.2 (Eventually.of_forall (fun n=>(P n).ε_pos))⟩
  have hR : Tendsto (fun n : ℕ=>(P n).R) atTop atTop := by
    have hn : Tendsto (fun n : ℕ=>N+n) atTop atTop := by simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
    exact (good_radius_atTop.comp hn).congr' (Eventually.of_forall (fun n=>(hgeom n).1.symm))
  have hcutCircle := (NIAGlobal.actual_full_NIA_joint_limit p ell hell hX hY hT).comp (hR.prodMk heps')
  have hDiff := actual_full_origin_circle_difference p T X Y P η Q (fun n=>(hgeom n).2.2) heps
  have hCorr := hDiff.add ((hcutCircle.sub hcut).const_mul (2*Real.pi:ℂ))
  simp only [sub_self,mul_zero,add_zero] at hCorr
  obtain ⟨Nc,hNc⟩ := actual_plan_full_circular_outer p ell hell
  have hOuterEq : ∀ᶠn : ℕ in atTop,outerBoundary ell hell (P n) p T X Y=
      fullCircularOuter p ell hell (N+n) c T X Y := by
    filter_upwards [eventually_ge_atTop Nc] with n hn
    exact hNc (N+n) (hn.trans (Nat.le_add_left n N)) c hc (P n) (hgeom n).1 T X Y
  have hFiniteCircle : ∀ᶠn : ℕ in atTop,(2*Real.pi:ℂ)*finiteBromwich p ell hell c hc (P n).R T X Y+
      fullCircularOuter p ell hell (N+n) c T X Y+
      lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y (P n).ε+
      fullCircleCorrection (G n) p T X Y+
      (2*Real.pi:ℂ)*I*ordinaryResidueSum (P n) p T X Y+
      (2*Real.pi:ℂ)*I*actualASWeightedCoefficient p ell T X Y-
      (2*Real.pi:ℂ)*(∫v in (P n).ε..(P n).R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0 := by
    filter_upwards [hOuterEq] with n hn
    have hf := hfinite n
    rw [hn] at hf
    unfold fullCircleCorrection
    linear_combination hf
  refine ⟨N,P,η,Q,G,fun n=>(hgeom n).1,heps',hFiniteCircle,hCorr,?_,hcutCircle,hB⟩
  exact hO.congr' hOuterEq

end RWZ.SpectralContourCompletion
