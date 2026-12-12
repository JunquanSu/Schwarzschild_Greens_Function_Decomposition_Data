import RWZ.GeneralASStokesContourMixedCircle

namespace RWZ
open Set Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 1800000

noncomputable def gascEntireNumerator (ell:ℕ) (r:ℂ) : ℂ :=
  Complex.exp ((removableASIndex ell:ℂ)*r)*(gsrP ell).eval r^2

theorem gasc_density_eq_gsr (ell:ℕ) : gascDensity ell=gsrDensity ell := rfl

theorem gasc_one_regular_eq (ell:ℕ) : gascOneQuotient (gascEntireNumerator ell)=gsrOneRegular ell := by
  funext t
  dsimp [gascOneQuotient,gascEntireNumerator]
  rw [gsr_p_center]
  rw [show (removableASIndex ell:ℂ)*(1+t)=(removableASIndex ell:ℂ)+(removableASIndex ell:ℂ)*t by ring,
    Complex.exp_add,mul_pow]
  dsimp [gsrOneRegular]
  push_cast
  ring

/-- Literal ACTUAL source circle equals the two ACTUAL local Laurent
coefficients supplied by the frozen finite-algebra producer. Its higher
pole is handled by native Cauchy/quotient recurrence, not a residue premise. -/
theorem gasc_actual_circle_residues (ell:ℕ) (hell:2≤ell) :
    (∮ z in C((0:ℂ),2),gascDensity ell z)=
      2*Real.pi*Complex.I*(gsrResidueZero ell+gsrResidueOne ell) := by
  have hf : Differentiable ℂ (gascEntireNumerator ell) := by
    have hp := (gsrP ell).differentiable
    change Differentiable ℂ (fun r:ℂ => Complex.exp ((removableASIndex ell:ℂ)*r)*(gsrP ell).eval r^2)
    fun_prop
  have he : (∮ z in C((0:ℂ),2),gascDensity ell z)=
      gascMixedCircle (gascEntireNumerator ell) (removableASIndex ell+1) := by
    apply circleIntegral.integral_congr (by norm_num : (0:ℝ)≤2)
    intro z hz
    rw [gasc_density_eq_gsr,gsr_density_rational ell hell
      (gasc_circle_zero_regular hz) (gasc_circle_one_regular hz)]
    rfl
  rw [he,gasc_mixed_circle_formula _ hf]
  have h0 : (-1:ℂ)^(removableASIndex ell+1)*gascEntireNumerator ell 0=gsrResidueZero ell := by
    simp only [gascEntireNumerator,gsrResidueZero,gsrZeroRegular,mul_zero,Complex.exp_zero,
      one_mul,zero_sub]
    rw [div_eq_mul_inv,←inv_pow,inv_neg_one]
    ring
  have h1 : miracleJet (gascOneQuotient (gascEntireNumerator ell)) (removableASIndex ell)=gsrResidueOne ell := by
    rw [gasc_one_regular_eq]
    simp only [gsrResidueOne,miracleJet,physicalTaylorCoeff,div_eq_mul_inv,mul_comm]
  rw [h0,h1]

theorem gasc_actual_stokes_residues (ell:ℕ) (hell:2≤ell) :
    Complex.I*(gascQPrime ell:ℂ)=2*Real.pi*Complex.I*(gsrResidueZero ell+gsrResidueOne ell) := by
  rw [gasc_actual_stokes_circle ell hell,gasc_actual_circle_residues ell hell]

theorem gasc_actual_qprime_value (ell:ℕ) (hell:2≤ell) :
    gascQPrime ell=2*Real.pi*(gsrResidueZero ell+gsrResidueOne ell).re := by
  have hi := congrArg Complex.im (gasc_actual_stokes_residues ell hell)
  simpa [Complex.mul_im,Complex.mul_re] using hi

/-- Actual nonzero Stokes slope for EVERY physical integer ell. -/
theorem gasc_actual_qprime_negative (ell:ℕ) (hell:2≤ell) :
    deriv (niaStrengthReal .axial ell) (gascGamma ell)<0 := by
  rw [gasc_actual_q_derivative ell hell,gasc_actual_qprime_value ell hell]
  exact mul_neg_of_pos_of_neg (by positivity) (gsr_actual_residue_sum_negative ell hell)

theorem gasc_actual_qprime_nonzero (ell:ℕ) (hell:2≤ell) :
    deriv (niaStrengthReal .axial ell) (gascGamma ell)≠0 :=
  (gasc_actual_qprime_negative ell hell).ne

end RWZ
