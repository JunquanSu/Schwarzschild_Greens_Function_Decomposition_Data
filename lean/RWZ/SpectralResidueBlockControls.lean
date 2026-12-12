import RWZ.SpectralResidueBlockPhysical

namespace RWZ.SpectralResidueBlock.Controls
open Set Complex SpectralContourCompletion

theorem fixture_denominator_nonzero : (1-I:ℂ)-(4-2*I)≠0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

/-- The center value of the OTHER principal part remains in the analytic
residual; exact two-center calibration. -/
theorem correct_other_principal_value : (5:ℂ)/((1-I)-(4-2*I))=(-3-I)/2 := by
  apply (div_eq_iff fixture_denominator_nonzero).mpr
  ring_nf
  norm_num

theorem wrong_other_principal_discarded : (5:ℂ)/((1-I)-(4-2*I))≠0 :=
  div_ne_zero (by norm_num) fixture_denominator_nonzero

theorem correct_center_residue : (2*Real.pi:ℂ)*I*(7:ℂ)=14*(Real.pi:ℂ)*I := by ring

theorem wrong_center_orientation_rejected :
    (2*Real.pi:ℂ)*I*(7:ℂ)≠ -14*(Real.pi:ℂ)*I := by
  rw [correct_center_residue]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi
  linarith [Real.pi_pos]

end RWZ.SpectralResidueBlock.Controls
