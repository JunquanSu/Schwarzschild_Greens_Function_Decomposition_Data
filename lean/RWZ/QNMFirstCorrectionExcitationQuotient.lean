import RWZ.QNMFirstCorrectionReflected
import RWZ.PhysicalQNMExcitationAlgebra

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def firstExcitationModel (ell : ℕ) (R : ℝ) (s : ℂ) : ℂ :=
  (1-(alpha ell:ℂ)/(sqrt R:ℂ))/(4*(π:ℂ)*horizonPeriodLeadingMu s*s)

theorem corrected_excitation_quotient (ell : ℕ) (R : ℝ) (s : ℂ) :
    (correctedHCoordinates ell R s).2/(4*(π:ℂ)*I)/(2*s)=firstExcitationModel ell R s := by
  have hlead := PhysicalQNMExcitation.leading_quotient s
  simp only [PhysicalIncidenceN1.mu,←horizon_period_leading_floquet_dictionary] at hlead
  convert congrArg (fun v : ℂ=>(1-(alpha ell:ℂ)/(sqrt R:ℂ))*v) hlead using 1
  · unfold correctedHCoordinates
    dsimp only
    simp only [div_eq_mul_inv]
    ring
  · unfold firstExcitationModel
    simp only [div_eq_mul_inv]
    ring

/-- Internal exact quotient estimate. The final selected physical
consumer supplies the actual W-numerator and actual frequency derivative
bounds, rather than accepting them as matching assumptions. -/
theorem first_excitation_quotient_error (ell : ℕ) (hell : 2≤ell)
    {a R CB CD : ℝ} {s : ℂ} (hR : 1≤R) (hCB : 0≤CB) (hCD : 0≤CD)
    (hs : ‖s+(R:ℂ)‖≤a) (hn : R/2≤‖s‖)
    (hd : 1≤‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s‖)
    (hB : ‖PhysicalQNMExcitation.hatB ell hell R s-(correctedHCoordinates ell R s).2‖≤CB/R)
    (hder : ‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s-4*(π:ℂ)*I‖≤CD/R) :
    ‖PhysicalQNMExcitation.hattedExcitation ell hell a R s-firstExcitationModel ell R s‖≤
      (CB+correctedHBound ell a*CD)/R^2 := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hmodel : 1≤‖4*(π:ℂ)*I‖ := by rw [PhysicalQNM.model_derivative_norm];linarith [Real.pi_gt_three]
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hb : ‖(correctedHCoordinates ell R s).2‖≤correctedHBound ell a :=
    (norm_snd_le _).trans (corrected_horizon_target_bound ell hR him)
  have he := PhysicalQNMExcitation.quotient_error hd hmodel hB hder hb
  rw [←corrected_excitation_quotient ell R s]
  have hid : PhysicalQNMExcitation.hattedExcitation ell hell a R s-
      (correctedHCoordinates ell R s).2/(4*(π:ℂ)*I)/(2*s)=
      (PhysicalQNMExcitation.hatB ell hell R s/
        deriv (PhysicalIncidenceProjector.hatA .axial ell hell a R 1) s-
        (correctedHCoordinates ell R s).2/(4*(π:ℂ)*I))/(2*s) := by
    simp only [PhysicalQNMExcitation.hattedExcitation,div_eq_mul_inv,mul_inv_rev,sub_mul]
    ring
  rw [hid,norm_div,norm_mul,Complex.norm_ofNat]
  have hden : R≤2*‖s‖ := by linarith only [hn]
  have hsum : 0≤CB/R+correctedHBound ell a*(CD/R) := by
    have hM := corrected_H_bound_nonneg ell a
    positivity
  exact ((div_le_div_of_nonneg_right he (by positivity : 0≤2*‖s‖)).trans
    (div_le_div_of_nonneg_left hsum hRp hden)).trans_eq (by ring)

end RWZ.QNMFirstCorrection
