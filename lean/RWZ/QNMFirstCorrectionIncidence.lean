import RWZ.QNMFirstCorrectionIncidenceModel

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual physical hatted incidence: first coefficient with O(1/R), on
the whole fixed frequency disk including lattice. Actual canonical UP,
period/projector, companion normalization and finite real transport are
all consumed; no desired first transfer/error/selection premise remains. -/
theorem actual_incidence_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖PhysicalIncidenceProjector.hatA .axial ell hell a R 1 s-firstIncidenceModel ell R s‖≤C/R := by
  obtain ⟨Rh,Ch,hRh,hCh,hH⟩ := actual_positive_horizon_coordinates_first ell hell ha
  obtain ⟨Ru,Cu,hRu,hCu,hU⟩ := actual_up_coordinates_first ell hell ha
  let MH := correctedHBound ell a
  let MU := correctedUBound ell a
  let Cd := 2*(Ch*(MU+Cu)+MH*Cu)
  let Cq := 4*‖(alpha ell:ℂ)‖^2*(horizonRegularizedLeadingPhaseBound a)^2
  have hMH : 0≤MH := corrected_H_bound_nonneg ell a
  have hMU : 0<MU := corrected_U_bound_pos ell a
  have hCd : 0<Cd := by dsimp [Cd];positivity
  have hCq : 0≤Cq := by dsimp [Cq];positivity
  refine ⟨max Rh (max Ru 1),Cd+Cq,hRh.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRhR : Rh≤R := (le_max_left _ _).trans hR
  have hRuR : Ru≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hh := hH R hRhR s hs
  have hu := hU R hRuR s hs
  have hdet : ‖horizonStateDet (PhysicalIncidenceN1.positiveCoordinates ell hell R s)
      (PhysicalIncidenceN1.upCoordinates ell a R s)-
      horizonStateDet (correctedHCoordinates ell R s) (correctedUCoordinates ell R s)‖≤Cd/R := by
    have he := PhysicalIncidenceN1.det_error (ε:=1/R) (CH:=Ch) (CU:=Cu) (MH:=MH) (MU:=MU)
      (by positivity) ((div_le_one hRp).mpr hR1) hCh.le hCu.le hMH
      (by simpa only [div_eq_mul_inv,one_mul] using hh)
      (by simpa only [div_eq_mul_inv,one_mul] using hu)
      (corrected_horizon_target_bound ell hR1 him) (corrected_UP_target_bound ell hR1 him)
    simpa only [Cd,div_eq_mul_inv,one_mul] using he
  have hquad : ‖horizonStateDet (correctedHCoordinates ell R s) (correctedUCoordinates ell R s)-
      firstIncidenceModel ell R s‖≤Cq/R := incidence_model_quadratic_error ell hRp him
  rw [PhysicalIncidenceN1.actual_wdet]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (horizonStateDet (correctedHCoordinates ell R s) (correctedUCoordinates ell R s)) _).trans
      ((add_le_add hdet hquad).trans_eq (by ring))

end RWZ.QNMFirstCorrection
