import RWZ.QNMFirstCorrectionReturnCoordinates
import RWZ.PhysicalIncidenceN1Incidence

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint ExteriorCriticalReturn
open scoped Topology

theorem far_height_common : farHeight=PhysicalIncidenceDisk.height := by
  have hh : π+2≤ExteriorCollar.farHeight := by linarith [ExteriorCollar.far_height_large,Real.pi_lt_four]
  simp only [farHeight,PhysicalIncidenceDisk.height,max_eq_left hh]

theorem fixed_return_final_z {R : ℝ} (hR : 0<R) (s : ℂ) (δ : ℝ) :
    affineBesselPoint s R (δ*R)+returnK s*((π-δ:ℝ):ℂ)=
      s*((1/R:ℝ):ℂ)-s*(I*(π:ℂ)) := by
  unfold affineBesselPoint returnK
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  ring

theorem fixed_return_real (ell : ℕ) (a : ℝ) {R : ℝ} (hR : 0<R) (s : ℂ) (δ : ℝ) :
    fixedReturnCoordinates ell a R s δ (π-δ)=
      (outgoingPlane ell a R farHeight s,horizonPeriodLeadingMu s*incomingPlane ell a R farHeight s) := by
  let z := affineBesselPoint s R (δ*R)+returnK s*((π-δ:ℝ):ℂ)
  let E := Complex.exp (s*(I*(π:ℂ)))
  have hplus : Complex.exp z*E=Complex.exp (s*((1/R:ℝ):ℂ)) := by
    rw [show E=Complex.exp (s*(I*(π:ℂ))) from rfl,←Complex.exp_add]
    congr 1
    rw [show z=s*((1/R:ℝ):ℂ)-s*(I*(π:ℂ)) from fixed_return_final_z hR s δ]
    ring
  have hminus : Complex.exp (-z)*E=horizonPeriodLeadingMu s*Complex.exp (-s*((1/R:ℝ):ℂ)) := by
    unfold horizonPeriodLeadingMu
    rw [show E=Complex.exp (s*(I*(π:ℂ))) from rfl,←Complex.exp_add,←Complex.exp_add]
    congr 1
    rw [show z=s*((1/R:ℝ):ℂ)-s*(I*(π:ℂ)) from fixed_return_final_z hR s δ]
    ring
  change planeCoordinates z (E • returnState ell a R farHeight s δ (π-δ))=_
  rw [return_endpoint_dictionary]
  apply Prod.ext
  · change Complex.exp z*(E*(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).1-
      E*(-(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).2))/2=_
    rw [show Complex.exp z*(E*(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).1-
      E*(-(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).2))/2=
      (Complex.exp z*E)*((ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).1+
        (ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).2)/2 by ring,hplus]
    rfl
  · change Complex.exp (-z)*(E*(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).1+
      E*(-(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).2))/2=_
    rw [show Complex.exp (-z)*(E*(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).1+
      E*(-(ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).2))/2=
      (Complex.exp (-z)*E)*((ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).1-
        (ExteriorCollar.collarFamily .axial ell a R farHeight 1 s).2)/2 by ring,hminus]
    unfold incomingPlane
    ring

theorem fixed_return_seed_error (ell : ℕ) (a δ : ℝ) {R C : ℝ} {s : ℂ}
    (hR : 0<R) (_hC : 0≤C) (hstrip : BesselAffineFrameStrip (affineBesselPoint s R (δ*R)))
    (hterminal : ‖transferState ell a R farHeight s (δ*R)-
      horizonCriticalTransferLeadingFrame false (affineBesselPoint s R (δ*R)) (correctedUPSeed ell R)‖≤C/R) :
    ‖fixedReturnCoordinates ell a R s δ 0-(1,2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))‖≤(Real.exp 2*C)/R := by
  let z := affineBesselPoint s R (δ*R)
  have hp : ‖Complex.exp z‖≤Real.exp 2 ∧ ‖Complex.exp (-z)‖≤Real.exp 2 := by
    constructor
    · rw [Complex.norm_exp];exact Real.exp_le_exp.mpr (by linarith only [hstrip.2])
    · rw [Complex.norm_exp,Complex.neg_re];exact Real.exp_le_exp.mpr (by linarith only [hstrip.1])
  have he := plane_coordinates_error z (transferState ell a R farHeight s (δ*R))
    (horizonCriticalTransferLeadingFrame false z (correctedUPSeed ell R))
  rw [plane_coordinates_corrected_model] at he
  have h0 : fixedReturnCoordinates ell a R s δ 0=planeCoordinates z (transferState ell a R farHeight s (δ*R)) := by
    simp only [fixedReturnCoordinates,Complex.ofReal_zero,mul_zero,add_zero,fixed_return_initial ell a hR]
    rfl
  rw [h0,Prod.norm_def]
  exact max_le (he.1.trans ((mul_le_mul hp.1 hterminal (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)))
    (he.2.trans ((mul_le_mul hp.2 hterminal (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)))

/-- Actual returned UP wave coefficients at +1/R, with the exact period
phase restored. The actual terminal/outer/return estimates are discharged;
no matching or chosen-seed hypothesis remains. -/
theorem actual_UP_return_coefficients_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖(outgoingPlane ell a R PhysicalIncidenceDisk.height s,
        horizonPeriodLeadingMu s*incomingPlane ell a R PhysicalIncidenceDisk.height s)-
        (1,2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))‖≤C/R := by
  obtain ⟨δ,Rt,Ct,hδ,hδ1,hδa,hRt,hCt,ht⟩ := actual_UP_terminal_first ell hell ha
  have hδπ : δ≤π := by linarith only [hδ1,Real.two_le_pi]
  obtain ⟨Cv,hCv,hv⟩ := fixed_return_coordinate_variation ell hell ha hδ hδπ hδa
  refine ⟨max Rt (besselAffineFrameDiskCutoff a),Cv+Real.exp 2*Ct,
    hRt.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRtR : Rt≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans hR
  have hRp : 0<R := hRt.trans_le hRtR
  have hstrip : BesselAffineFrameStrip (affineBesselPoint s R (δ*R)) := by
    simpa only [←bessel_affine_frame_disk_point_affine,affineBesselPoint,besselAffineFrameDiskPoint] using
      long_path_strip ha.le hRg hs hδ.le hδa (δ*R)
        (show δ*R∈window δ R from ⟨by nlinarith only [hδ,hRp],le_rfl⟩)
  have hterminal : ‖transferState ell a R farHeight s (δ*R)-
      horizonCriticalTransferLeadingFrame false (affineBesselPoint s R (δ*R)) (correctedUPSeed ell R)‖≤Ct/R := by
    rw [corrected_UP_end_exact]
    exact ht R hRtR s hs
  have hseed := fixed_return_seed_error ell a δ hRp hCt.le hstrip hterminal
  have hvar := hv R hRg s hs
  have he : ‖fixedReturnCoordinates ell a R s δ (π-δ)-
      ((1,2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ)):RadialState)‖≤(Cv+Real.exp 2*Ct)/R :=
    (norm_sub_le_norm_sub_add_norm_sub
    (fixedReturnCoordinates ell a R s δ (π-δ)) (fixedReturnCoordinates ell a R s δ 0)
    ((1,2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ)):RadialState)).trans
      ((add_le_add hvar hseed).trans_eq (by ring))
  rwa [fixed_return_real ell a hRp s δ,far_height_common] at he

end RWZ.QNMFirstCorrection
