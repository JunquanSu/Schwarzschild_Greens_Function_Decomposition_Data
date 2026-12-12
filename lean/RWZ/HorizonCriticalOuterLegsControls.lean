import RWZ.HorizonCriticalOuterLegs
import RWZ.ExteriorInverseGlobal

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_critical_outer_legs_control_actual_dictionary (ell : ℕ) (h t : ℝ) :
    horizonPeriodPotential .axial ell h t =
      physicalComplexRW (multipoleL ell) (-Complex.exp ((-h:ℝ)+(t:ℂ)*Complex.I)) := rfl

theorem horizon_critical_outer_legs_control_periodic_argument (h t : ℝ) :
    horizonPeriodArgument h (t+2*Real.pi)=horizonPeriodArgument h t := by
  have he : ((-h:ℝ):ℂ)+((t+2*Real.pi:ℝ):ℂ)*Complex.I =
      (((-h:ℝ):ℂ)+(t:ℂ)*Complex.I)+(2*(Real.pi:ℂ)*Complex.I) := by push_cast; ring
  unfold horizonPeriodArgument
  rw [he,Complex.exp_periodic]

theorem horizon_critical_outer_legs_control_actual_periodic
    (p : Parity) (ell : ℕ) (h t : ℝ) :
    horizonPeriodPotential p ell h (t+2*Real.pi)=horizonPeriodPotential p ell h t := by
  simp only [horizonPeriodPotential,horizon_critical_outer_legs_control_periodic_argument]

/-- The right exterior radial inverse cannot be periodically reset, even
though the exponential source is periodic. This control uses its actual
principal-radial-Log inverse theorem, rather than a formal branch label. -/
theorem horizon_critical_outer_legs_control_reject_exterior_reset
    (X : ℂ) (hX : 0 < X.re) :
    exteriorComplexRho (X+2*(Real.pi:ℂ)*Complex.I) ≠ exteriorComplexRho X := by
  have hX' : 0 < (X+2*(Real.pi:ℂ)*Complex.I).re := by simpa using hX
  intro he
  have h := congrArg exteriorComplexTortoise he
  rw [(exterior_complex_inverse _ hX').2,(exterior_complex_inverse _ hX).2] at h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_im,Complex.I_re,mul_zero,zero_mul,add_zero,mul_one] at hi
  norm_num [Complex.mul_re,Complex.mul_im] at hi
  linarith [Real.pi_pos]

theorem horizon_critical_outer_legs_control_free_plus (s : ℂ) (t : ℝ) :
    horizonCriticalOuterLegFree s t (1,1) =
      (Complex.exp (Complex.I*s*(t:ℂ)),Complex.exp (Complex.I*s*(t:ℂ))) := by
  simpa using horizon_critical_outer_leg_free_column s 1 t (Or.inl rfl)

theorem horizon_critical_outer_legs_control_free_minus (s : ℂ) (t : ℝ) :
    horizonCriticalOuterLegFree s t (1,-1) =
      (Complex.exp (-(Complex.I*s)*(t:ℂ)),-Complex.exp (-(Complex.I*s)*(t:ℂ))) := by
  simpa using horizon_critical_outer_leg_free_column s (-1) t (Or.inr rfl)

theorem horizon_critical_outer_legs_control_wrong_derivative :
    horizonCriticalOuterLegFree 0 1 (1,-1) ≠ ((1:ℂ),1) := by
  rw [horizon_critical_outer_legs_control_free_minus]
  norm_num

theorem horizon_critical_outer_legs_control_wholemass_rejected :
    1/((16:ℝ)*(1/16))=1 ∧ ¬ (1:ℝ) ≤ 1/4 := by norm_num

theorem horizon_critical_outer_legs_control_truncated_rate :
    1/((16:ℝ)*(1/4))=1/4 := by norm_num

theorem horizon_critical_outer_legs_control_closed_disk :
    ‖((-16:ℂ)+3/5+4/5*Complex.I)+16‖=1 ∧
      |((-16:ℂ)+3/5+4/5*Complex.I).im| ≤ 1 := by
  constructor
  · rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  · norm_num [abs_of_pos (by norm_num : (0:ℝ)<4/5)]

end RWZ
