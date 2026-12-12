import RWZ.QNMFirstCorrectionIncidence
import RWZ.PhysicalQNMZeros

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

noncomputable def rootProfileCoefficient (ell : ℕ) : ℂ := (4/3:ℂ)*(1+I)*(alpha ell:ℂ)
noncomputable def firstRootShift (ell : ℕ) (R : ℝ) : ℂ :=
  (I-1)*(alpha ell:ℂ)/(3*(π:ℂ)*(sqrt R:ℂ))

theorem reciprocal_period_translate (n : ℕ) (s : ℂ) :
    (horizonPeriodLeadingMu s)⁻¹^2=
      -(1/3:ℂ)*Complex.exp (-4*(π:ℂ)*I*(s-center n)) := by
  have he := model_translate n s
  rw [model_floquet,←horizon_period_leading_floquet_dictionary] at he
  linear_combination (1/3:ℂ)*he

theorem first_incidence_translate (ell n : ℕ) (R : ℝ) (s : ℂ) :
    firstIncidenceModel ell R s=
      1-Complex.exp (-4*(π:ℂ)*I*(s-center n))+
        (rootProfileCoefficient ell/(sqrt R:ℂ))*Complex.exp (-4*(π:ℂ)*I*(s-center n)) := by
  rw [firstIncidenceModel,reciprocal_period_translate]
  unfold rootProfileCoefficient
  ring

/-- Exact complex Taylor remainder, independent of the physical family.
Both the quadratic exponential error and the profile-times-displacement
term are retained before the actual root consumer is invoked. -/
theorem exp_profile_linear_error (z c : ℂ) (hz : ‖z‖≤1) :
    ‖(1-Complex.exp z+c*Complex.exp z)-(-z+c)‖≤‖z‖^2+‖c‖*(2*‖z‖) := by
  have he : (1-Complex.exp z+c*Complex.exp z)-(-z+c)=
      -(Complex.exp z-1-z)+c*(Complex.exp z-1) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg] using Complex.norm_exp_sub_one_sub_id_le hz)
    (by rw [norm_mul];exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hz) (norm_nonneg c)))

theorem root_phase_small (n : ℕ) {s : ℂ} (hs : s∈closedBall (center n) radius) :
    ‖-4*(π:ℂ)*I*(s-center n)‖≤1 := by
  have hd : ‖s-center n‖≤radius := by simpa only [mem_closedBall,dist_eq_norm] using hs
  rw [norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_neg,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ 4*π*radius := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (1/16:ℝ) := by unfold radius;field_simp [Real.pi_ne_zero];ring
    _ ≤ 1 := by norm_num

theorem first_root_linear_identity (ell n : ℕ) {R : ℝ} (hR : 0<R) (s : ℂ) :
    4*(π:ℂ)*I*((s-center n)-firstRootShift ell R)=
      4*(π:ℂ)*I*(s-center n)+rootProfileCoefficient ell/(sqrt R:ℂ) := by
  have hπ : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (sqrt R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hR).ne'
  unfold firstRootShift rootProfileCoefficient
  field_simp [hπ,hsq]
  ring_nf
  simp only [I_sq]
  ring

end RWZ.QNMFirstCorrection
