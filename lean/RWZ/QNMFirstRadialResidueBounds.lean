import RWZ.QNMFirstRadialResidueModel

namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- alpha<0 supplies denominator safety for every R, with no fitted cutoff. -/
theorem bModel_inverse_bound (ell : ℕ) (hell : 2≤ell) {a R : ℝ} {s : ℂ}
    (hs : ‖s+(R:ℂ)‖≤a) : ‖(bModel ell R s)⁻¹‖≤PhysicalIncidenceN1.muBound a := by
  have hm := (PhysicalIncidenceN1.mu_norm_bounds hs).1
  have he := eta_ge_one ell hell R
  have hep := eta_pos ell hell R
  have hF : 0<PhysicalIncidenceN1.muBound a := Real.exp_pos _
  rw [bModel,inv_div,norm_div,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hep]
  apply (div_le_iff₀ (by positivity : 0<2*eta ell R)).mpr
  calc
    _ ≤ PhysicalIncidenceN1.muBound a := hm
    _ ≤ _ := by nlinarith

theorem negative_profile_bound (ell : ℕ) (hell : 2≤ell) {a R : ℝ} {s : ℂ}
    (hs : ‖s+(R:ℂ)‖≤a) : ‖negativeProfile ell R s‖≤PhysicalIncidenceN1.muBound a := by
  have hm := PhysicalIncidenceN1.mu_norm_bounds hs
  have he := eta_ge_one ell hell R
  have hep := eta_pos ell hell R
  have hF : 0<PhysicalIncidenceN1.muBound a := Real.exp_pos _
  rw [negativeProfile,norm_div,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hep]
  apply (div_le_iff₀ (by positivity : 0<2*eta ell R)).mpr
  have hh := (norm_sub_le (PhysicalIncidenceN1.mu s) ((PhysicalIncidenceN1.mu s)⁻¹)).trans (add_le_add hm.1 hm.2)
  nlinarith

theorem profile_value_bound (ell : ℕ) (hell : 2≤ell) {a R : ℝ} {s : ℂ}
    (hs : ‖s+(R:ℂ)‖≤a) (X : ℝ) :
    ‖profileValue ell R s X‖≤1+PhysicalIncidenceN1.muBound a := by
  by_cases hx : 0<X
  · simp only [profileValue,if_pos hx,norm_one]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · simp only [profileValue,if_neg hx]
    exact (negative_profile_bound ell hell hs).trans (by linarith)

theorem profile_state_bound (ell : ℕ) (hell : 2≤ell) {a R : ℝ} {s : ℂ}
    (hs : ‖s+(R:ℂ)‖≤a) (X : ℝ) :
    ‖profileState ell R s X‖≤1+PhysicalIncidenceN1.muBound a := by
  by_cases hx : 0<X
  · simp only [profileState,if_pos hx,Prod.norm_def,norm_one,norm_neg,max_self]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · simp only [profileState,if_neg hx,Prod.norm_def,max_self]
    exact (negative_profile_bound ell hell hs).trans (by linarith)

theorem eta_norm_bound (ell : ℕ) {R : ℝ} (hR : 1≤R) :
    ‖(eta ell R:ℂ)‖≤1+‖(QNMFirstCorrection.alpha ell:ℂ)‖ := by
  rw [eta_cast]
  have hh := QNMFirstCorrection.half_scalar_bound (QNMFirstCorrection.alpha ell:ℂ) hR
  calc
    _ ≤ ‖(1:ℂ)‖+‖(QNMFirstCorrection.alpha ell:ℂ)/(sqrt R:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add_left hh 1

/-- Actual-frequency excitation model is O(1/R), uniformly on the disk. -/
theorem first_excitation_model_bound (ell : ℕ) {a R : ℝ} {s : ℂ}
    (hR : 1≤R) (hs : ‖s+(R:ℂ)‖≤a) (hn : R/2≤‖s‖) :
    ‖QNMFirstCorrection.firstExcitationModel ell R s‖≤
      (2*(1+‖(QNMFirstCorrection.alpha ell:ℂ)‖)*PhysicalIncidenceN1.muBound a)/R := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hF : 0<PhysicalIncidenceN1.muBound a := Real.exp_pos _
  have hpi : ‖(1:ℂ)/(4*(π:ℂ))‖≤1 := by
    rw [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity : 0<4*π)).mpr (by linarith [Real.pi_gt_three])
  have hid : QNMFirstCorrection.firstExcitationModel ell R s=
      (eta ell R:ℂ)*((1:ℂ)/(4*(π:ℂ)))*(PhysicalIncidenceN1.mu s)⁻¹/s := by
    rw [QNMFirstCorrection.firstExcitationModel,←eta_cast]
    simp only [PhysicalIncidenceN1.mu,←horizon_period_leading_floquet_dictionary,div_eq_mul_inv]
    ring
  rw [hid,norm_div,norm_mul,norm_mul]
  calc
    _ ≤ ((1+‖(QNMFirstCorrection.alpha ell:ℂ)‖)*1*PhysicalIncidenceN1.muBound a)/‖s‖ := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul (eta_norm_bound ell hR) hpi (norm_nonneg _) (by positivity))
        (PhysicalIncidenceN1.mu_norm_bounds hs).2 (norm_nonneg _) (by positivity)) (norm_nonneg s)
    _ ≤ ((1+‖(QNMFirstCorrection.alpha ell:ℂ)‖)*1*PhysicalIncidenceN1.muBound a)/(R/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hn
    _ = _ := by ring

end RWZ.QNMFirstRadialResidue
