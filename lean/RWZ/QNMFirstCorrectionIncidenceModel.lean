import RWZ.QNMFirstCorrectionHorizonPositive
import RWZ.QNMFirstCorrectionUPWave

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def firstIncidenceModel (ell : ℕ) (R : ℝ) (s : ℂ) : ℂ :=
  1+3*(horizonPeriodLeadingMu s)⁻¹^2-
    4*(1+I)*((alpha ell:ℂ)/(sqrt R:ℂ))*(horizonPeriodLeadingMu s)⁻¹^2
noncomputable def correctedUBound (ell : ℕ) (a : ℝ) : ℝ :=
  1+2*(1+‖(alpha ell:ℂ)‖)*horizonRegularizedLeadingPhaseBound a

theorem corrected_U_bound_pos (ell : ℕ) (a : ℝ) : 0<correctedUBound ell a := by
  dsimp [correctedUBound,horizonRegularizedLeadingPhaseBound]
  positivity

theorem corrected_UP_target_bound (ell : ℕ) {a R : ℝ} {s : ℂ}
    (hR : 1≤R) (him : |s.im|≤a) : ‖correctedUCoordinates ell R s‖≤correctedUBound ell a := by
  have hA := half_scalar_bound (alpha ell:ℂ) hR
  have hn : ‖2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ)‖≤2*(1+‖(alpha ell:ℂ)‖) := by
    have he : 2*(alpha ell:ℂ)/(sqrt R:ℂ)=2*((alpha ell:ℂ)/(sqrt R:ℂ)) := by ring
    rw [he]
    have hh := norm_add_le (2*I) (2*((alpha ell:ℂ)/(sqrt R:ℂ)))
    simp only [norm_mul,norm_I,Complex.norm_ofNat,mul_one] at hh
    exact hh.trans (by linarith only [hA])
  have hm := horizon_regularized_leading_phase_bound him
  change max ‖(2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))/(horizonPeriodLeadingMu s)‖ ‖(1:ℂ)‖≤_
  rw [div_eq_mul_inv,norm_mul,norm_one]
  apply max_le
  · exact (mul_le_mul hn hm (norm_nonneg _) (by positivity)).trans
      (by dsimp [correctedUBound];linarith)
  · exact le_add_of_nonneg_right (by dsimp [horizonRegularizedLeadingPhaseBound];positivity)

theorem corrected_incidence_exact (ell : ℕ) (R : ℝ) (s : ℂ) :
    horizonStateDet (correctedHCoordinates ell R s) (correctedUCoordinates ell R s)-firstIncidenceModel ell R s=
      4*I*((alpha ell:ℂ)/(sqrt R:ℂ))^2*(horizonPeriodLeadingMu s)⁻¹^2 := by
  simp only [horizonStateDet,correctedHCoordinates,correctedUCoordinates,firstIncidenceModel,Prod.fst,Prod.snd]
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [I_sq]
  ring

theorem incidence_model_quadratic_error (ell : ℕ) {a R : ℝ} {s : ℂ}
    (hR : 0<R) (him : |s.im|≤a) :
    ‖horizonStateDet (correctedHCoordinates ell R s) (correctedUCoordinates ell R s)-firstIncidenceModel ell R s‖≤
      (4*‖(alpha ell:ℂ)‖^2*(horizonRegularizedLeadingPhaseBound a)^2)/R := by
  rw [corrected_incidence_exact,norm_mul,norm_mul,norm_mul,norm_I,Complex.norm_ofNat,mul_one,norm_pow,norm_pow]
  have ha : ‖(alpha ell:ℂ)/(sqrt R:ℂ)‖^2=‖(alpha ell:ℂ)‖^2/R := by
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (sqrt_nonneg R),div_pow,sq_sqrt hR.le]
  rw [ha]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (horizon_regularized_leading_phase_bound him) 2) (by positivity)).trans_eq (by ring)

end RWZ.QNMFirstCorrection
