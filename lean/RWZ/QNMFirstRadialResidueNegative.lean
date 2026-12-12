import RWZ.QNMFirstRadialResidueBounds

namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Whole-disk negative-observer first profile of the SAME actual
Hhat/Bhat analytic family. At-root physical UP identification follows
separately from the actual connection. All inverse and error premises
are discharged here; neither factor nor a multiplier gap is divided out. -/
theorem actual_negative_mode_disk_ready (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s=>QNMResidueAllPositions.mode ell hell R s X) (closedBall (-(R:ℂ)) a) ∧
      ∀s : ℂ,‖s+(R:ℂ)‖≤a →hatB ell hell R s≠0 ∧
        ‖QNMResidueAllPositions.mode ell hell R s X-
          (negativeProfile ell R s,negativeProfile ell R s)‖≤C/R := by
  obtain ⟨Rh,CH,hRh,hCH,hH⟩ := QNMSharpRadial.actual_negative_ready ell hell ha hX
  obtain ⟨Rb,CB,_hRb,hCB,hB⟩ := QNMFirstCorrection.actual_reflected_numerator_first ell hell ha
  obtain ⟨Rs,_hRs,hsafe⟩ := QNMResidueAllPositions.actual_hatB_safe ell hell ha
  obtain ⟨Ra,CA,_hRa,_hCA,hA⟩ := QNMResidueAllPositions.actual_mode_disk_ready ell hell ha hX.ne
  let F := PhysicalIncidenceN1.muBound a
  let H := PhysicalIncidenceN1.hBound a
  let C := F*CH+F^2*CB*H
  have hF : 0<F := Real.exp_pos _
  have hHt : 0<H := by dsimp [H,PhysicalIncidenceN1.hBound,PhysicalIncidenceN1.muBound]; positivity
  refine ⟨max Rh (max Rb (max Rs Ra)),C,lt_of_lt_of_le hRh (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR
  have hRhR := (le_max_left _ _).trans hR
  have hRbR := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRsR := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hRaR := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  refine ⟨(hA R hRaR).1,?_⟩
  intro s hs
  obtain ⟨_,hb0,hbi⟩ := (hsafe R hRsR).2 s hs
  have hb := hB R hRbR s hs
  rw [←bModel_dictionary] at hb
  have hh := hH R hRhR s hs
  have ht : ‖((PhysicalIncidenceProjector.factor s,PhysicalIncidenceProjector.factor s):RadialState)‖≤H := by
    simpa only [QNMResidueAllPositions.hattedTarget,if_neg (not_lt.mpr hX.le),QNMActualHorizon.target_factor]
      using QNMResidueAllPositions.hatted_target_bound hs X
  have he := QNMResidueAllPositions.vector_quotient_error hb0 (bModel_nonzero ell hell R s) hF.le hbi
    (bModel_inverse_bound ell hell hs) hh hb ht
  have hid : (bModel ell R s)⁻¹ • ((PhysicalIncidenceProjector.factor s,PhysicalIncidenceProjector.factor s):RadialState)=
      (negativeProfile ell R s,negativeProfile ell R s) := by
    simp only [Prod.smul_mk,smul_eq_mul,negative_profile_dictionary ell hell R s]
  rw [hid] at he
  refine ⟨hb0,?_⟩
  change ‖QNMResidueAllPositions.mode ell hell R s X-_‖≤_
  have hw : QNMResidueAllPositions.mode ell hell R s X=
      (hatB ell hell R s)⁻¹ • QNMActualHorizon.negativeWeighted ell hell R s X := by
    rw [QNMResidueAllPositions.mode,QNMResidueAllPositions.weightedH_negative hX]
  rw [hw]
  exact he.trans_eq (by dsimp [C,F,H];ring)

end RWZ.QNMFirstRadialResidue
