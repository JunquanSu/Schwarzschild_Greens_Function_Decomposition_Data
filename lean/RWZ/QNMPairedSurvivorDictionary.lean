import RWZ.QNMPairedSurvivorModelRate

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Exact exponential shift; the ACTUAL root phase is kept. -/
theorem mu_shift (n : ℕ) (s : ℂ) : PhysicalIncidenceN1.mu s=
    PhysicalIncidenceN1.mu (PhysicalQNM.center n)*
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n)) := by
  simp only [PhysicalIncidenceN1.mu,horizonFloquetMultiplier,←Complex.exp_add]
  congr 1
  ring

theorem exp_shift_inverse (z : ℂ) : Complex.exp (-2*(Real.pi:ℂ)*Complex.I*z)=
    (Complex.exp (2*(Real.pi:ℂ)*Complex.I*z))⁻¹ := by
  rw [show -2*(Real.pi:ℂ)*Complex.I*z= -(2*(Real.pi:ℂ)*Complex.I*z) by ring,Complex.exp_neg]

theorem factor_shift (n : ℕ) (s : ℂ) :
    1-(PhysicalIncidenceN1.mu s)⁻¹^2=(4/3:ℂ)*factorRatio (s-PhysicalQNM.center n) := by
  rw [mu_shift n s,mul_inv_rev,mul_pow,QNMResidueAllPositions.center_inverse_square]
  have he : ((Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n)))⁻¹)^2=
      Complex.exp (-4*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n)) := by
    rw [←Complex.exp_neg,pow_two,←Complex.exp_add]
    congr 1
    ring
  rw [he]
  unfold factorRatio
  ring

/-- Literal positive-source model and its centered ratio. No asymptotic
premise enters this finite algebra identity. -/
theorem positive_model_dictionary (n : ℕ) {s eta : ℂ} (_hs : s≠0) :
    -eta/(4*(Real.pi:ℂ)*s*PhysicalIncidenceN1.mu s)=
      (1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ)))*
      (-(realCenter n:ℂ)/s)*(eta*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n))) := by
  rw [mu_shift n s,exp_shift_inverse]
  field_simp only [_hs,PhysicalIncidenceN1.mu_nonzero _,Complex.exp_ne_zero,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne']
  ring_nf
  rw [mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne')]

/-- Literal cross-source model. Both spatial orders have the SAME source
normalization and centered ratio. -/
theorem cross_model_dictionary (n : ℕ) {s : ℂ} (_hs : s≠0) :
    Complex.I*(1-(PhysicalIncidenceN1.mu s)⁻¹^2)/(8*(Real.pi:ℂ)*s)=
      (-Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)))*
      (-(realCenter n:ℂ)/s)*factorRatio (s-PhysicalQNM.center n) := by
  rw [factor_shift]
  field_simp [_hs,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne']
  ring

/-- Literal negative-source model. Its factor eta is not silently dropped. -/
theorem negative_model_dictionary (n : ℕ) {s eta : ℂ} (_hs : s≠0) (_heta : eta≠0) :
    (PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹)^2/
      (16*(Real.pi:ℂ)*s*PhysicalIncidenceN1.mu s*eta)=
      (1/(3*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ)))*
      (-(realCenter n:ℂ)/s)*
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n))*
        factorRatio (s-PhysicalQNM.center n)*factorRatio (s-PhysicalQNM.center n)*eta⁻¹) := by
  have hid : (PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹)^2/
      (16*(Real.pi:ℂ)*s*PhysicalIncidenceN1.mu s*eta)=
      PhysicalIncidenceN1.mu s*(1-(PhysicalIncidenceN1.mu s)⁻¹^2)^2/(16*(Real.pi:ℂ)*s*eta) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    linear_combination ((PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹^3)/
      (16*(Real.pi:ℂ)*s*eta))*(mul_inv_cancel₀ (PhysicalIncidenceN1.mu_nonzero s))

  rw [hid,factor_shift,mu_shift n s]
  have h := QNMResidueAllPositions.center_mu_square n
  field_simp only [_hs,_heta,PhysicalIncidenceN1.mu_nonzero _,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne']
  linear_combination (Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n))*
    factorRatio (s-PhysicalQNM.center n)^2*(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹/
      (9*(Real.pi:ℂ)*s*eta))*h -
    (PhysicalIncidenceN1.mu (PhysicalQNM.center n)*
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n))*
      factorRatio (s-PhysicalQNM.center n)^2/(9*(Real.pi:ℂ)*s*eta))*
        (mul_inv_cancel₀ (PhysicalIncidenceN1.mu_nonzero (PhysicalQNM.center n))) +
    (Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s-PhysicalQNM.center n))*
      factorRatio (s-PhysicalQNM.center n)^2*(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹/
        (3*(Real.pi:ℂ)*s*eta))*
          (mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (realCenter_pos n).ne'))

end RWZ.QNMPairedSurvivor
