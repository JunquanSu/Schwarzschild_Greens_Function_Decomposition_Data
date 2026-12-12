import RWZ.SpecialFrequencyStrengthContourRaySelection
import Mathlib.Data.Real.Pi.Bounds

namespace RWZ
open Set Filter Metric Complex ExteriorCollar
open scoped Topology ComplexConjugate
set_option maxHeartbeats 2000000

theorem strength_contour_far_domain_conj {X:ℂ} (hX:X∈exteriorFarDomain) :
    conj X∈exteriorFarDomain := by
  simpa only [exteriorFarDomain,exteriorFarSector,mem_setOf_eq,norm_conj,conj_re,conj_im,abs_neg] using hX

/-- Conjugation preserves the ACTUAL far inverse root and its principal
Log. This is obtained by fixed-point uniqueness, not by periodicity. -/
theorem strength_contour_far_inverse_conj {X:ℂ} (hX:X∈exteriorFarDomain) :
    exteriorFarRho (conj X)=conj (exteriorFarRho X) := by
  have hi := exterior_far_inverse X hX
  have hXc := strength_contour_far_domain_conj hX
  have hb : conj (exteriorFarRho X)∈closedBall (conj X) (‖conj X‖/4) := by
    rw [mem_closedBall,dist_eq_norm,←map_sub,norm_conj,norm_conj]
    linarith [hi.2.1,norm_nonneg X]
  have he : exteriorComplexTortoise (conj (exteriorFarRho X))=conj X := by
    change conj (exteriorFarRho X)+log (conj (exteriorFarRho X)-1)=conj X
    rw [show conj (exteriorFarRho X)-1=conj (exteriorFarRho X-1) by simp,
      log_conj _ (Complex.slitPlane_arg_ne_pi hi.2.2.1),←map_add,hi.1]
  exact (exterior_far_unique (conj X) (conj (exteriorFarRho X)) hXc hb he).symm

theorem strength_contour_point_conj (σ t:ℝ) :
    strengthContourPoint (-σ) t=conj (strengthContourPoint σ t) := by
  simp [strengthContourPoint,point,base,ExteriorCollar.speed]

theorem strength_contour_rho_conj {σ t:ℝ} (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    strengthContourRho (-σ) t=conj (strengthContourRho σ t) := by
  have hm : -σ=1 ∨ -σ=-1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [strength_contour_rho_far hm ht,strength_contour_rho_far hσ ht,
    strength_contour_point_conj,strength_contour_far_inverse_conj (strength_contour_point_far hσ ht)]

theorem strength_contour_rho_upper_height {t:ℝ} (ht:0≤t) :
    0<(strengthContourRho 1 t).im := by
  have hh := (strength_contour_rho_coordinates (Or.inl rfl) ht).1
  have hB : 8<bankDerivativeHeight := by
    have hb := ExteriorCollar.far_height_large
    dsimp [bankDerivativeHeight]; linarith
  norm_num only [one_mul] at hh
  linarith [Real.pi_lt_four]

theorem strength_contour_rho_norm_upper {σ t:ℝ} (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    ‖strengthContourRho σ t‖ ≤ 3*(1+bankDerivativeHeight+t) := by
  have hi := exterior_far_inverse _ (strength_contour_point_far hσ ht)
  rw [←strength_contour_rho_far hσ ht] at hi
  have hB := bank_derivative_height_positive
  have hbase : ‖base 1 bankDerivativeHeight σ‖≤1+bankDerivativeHeight := by
    have hh := norm_add_le (1:ℂ) ((σ*bankDerivativeHeight:ℝ)*Complex.I)
    rcases hσ with rfl|rfl <;> simpa [base,norm_mul,abs_of_pos hB] using hh
  have hx : ‖strengthContourPoint σ t‖≤1+bankDerivativeHeight+2*t := by
    have hh := norm_add_le (base 1 bankDerivativeHeight σ) (speed bankDerivativeTilt σ*(t:ℂ))
    have hv := speed_norm_upper (bank_derivative_admissible hσ).2.2.1 hσ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    change ‖strengthContourPoint σ t‖ ≤ _ at hh
    nlinarith
  have hp := norm_add_le (strengthContourRho σ t-strengthContourPoint σ t) (strengthContourPoint σ t)
  rw [sub_add_cancel] at hp
  linarith [hi.2.1]

end RWZ
