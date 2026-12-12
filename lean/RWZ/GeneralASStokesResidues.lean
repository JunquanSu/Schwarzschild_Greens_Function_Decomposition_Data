import RWZ.GeneralASStokesResiduesControls

/-! Immutable finite-algebra producer for Rawls's analytic Stokes consumer.
No circle, path, qprime or finite-part theorem is assumed or asserted here. -/
namespace RWZ

theorem gsr_actual_residues_real (ell : ℕ) (hell : 2≤ell) :
    (gsrResidueZero ell).im=0 ∧ (gsrResidueOne ell).im=0 := by
  rw [gsr_actual_zero_formula ell hell,gsr_actual_one_formula ell hell]
  exact ⟨Complex.ofReal_im _,Complex.ofReal_im _⟩

theorem gsr_actual_residues_negative (ell : ℕ) (hell : 2≤ell) :
    (gsrResidueZero ell).re<0 ∧ (gsrResidueOne ell).re<0 :=
  ⟨gsr_actual_zero_negative ell hell,gsr_actual_one_negative ell hell⟩

theorem gsr_actual_residue_sum_negative (ell : ℕ) (hell : 2≤ell) :
    (gsrResidueZero ell+gsrResidueOne ell).re<0 := by
  rw [Complex.add_re]
  exact add_neg (gsr_actual_zero_negative ell hell) (gsr_actual_one_negative ell hell)

theorem gsr_actual_residue_sum_nonzero (ell : ℕ) (hell : 2≤ell) :
    gsrResidueZero ell+gsrResidueOne ell≠0 := by
  intro h
  have hh := gsr_actual_residue_sum_negative ell hell
  rw [h] at hh
  norm_num at hh

theorem gsr_actual_origin_pole_nonzero (ell : ℕ) (hell : 2≤ell) :
    gsrZeroRegular ell 0≠0 := by
  intro h
  have hh := gsr_actual_zero_negative ell hell
  change (gsrZeroRegular ell 0).re<0 at hh
  rw [h] at hh
  norm_num at hh

/-- Omitting the origin contribution is rejected for every integer ell. -/
theorem gsr_actual_origin_cannot_be_omitted (ell : ℕ) (hell : 2≤ell) :
    gsrResidueZero ell+gsrResidueOne ell≠gsrResidueOne ell := by
  intro h
  have hz : gsrResidueZero ell=0 := by exact add_right_cancel (h.trans (zero_add _).symm)
  exact gsr_actual_origin_pole_nonzero ell hell hz

end RWZ
