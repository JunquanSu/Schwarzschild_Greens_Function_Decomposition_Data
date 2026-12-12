import RWZ.QNMFloquetResiduePhysical

namespace RWZ.QNMFloquetResiduePhysical.Controls
open Complex Set Filter ExteriorJost
open scoped Topology ComplexConjugate

/-- Actual selected-root suffix, not a synthetic root substituted into it. -/
theorem actual_ell2_both_banks :
    ∃ N0 : ℕ,∀ n : ℕ,N0≤n →
      RootDictionary .axial 2 (by decide) 1 1 (PhysicalQNMZeros.sPole 2 (by decide) n) ∧
      RootDictionary .axial 2 (by decide) (-1) 1 (conj (PhysicalQNMZeros.sPole 2 (by decide) n)) :=
  actual_selected_both_banks 2 (by decide) 1 (by norm_num)

theorem sample_bank : (-1/3-Complex.I:ℂ)∈rayDampingDomain 1 := by
  norm_num [rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im]

theorem actual_polar_kappa_analytic : AnalyticAt ℂ (kappa .polar 2 1 1) (-1/3-Complex.I) :=
  kappa_analytic .polar 2 (by decide) (Or.inl rfl) 1 (by norm_num) sample_bank

theorem actual_axial_out_analytic : AnalyticAt ℂ (outState .axial 2 (by decide) 1) (-1/3-Complex.I) :=
  out_analytic .axial 2 (by decide) 1 sample_bank

theorem canonical_row_sign : horizonStateDet ((1,1):RadialState) ((1,-1):RadialState)= -2 := by
  norm_num [horizonStateDet]

theorem wrong_shared_row_rejected : horizonStateDet ((1,1):RadialState) ((1,1):RadialState)≠ -2 := by
  norm_num [horizonStateDet]

/-- Known finite controls use gap=3-1/3, a=2, Ainc'=1, Aref=1/2. -/
theorem known_scalar_residue : ((1/2:ℂ)/(-2*1*1))= -(3-1/3)/(2*1*((3-1/3)*2*1)) := by
  exact QNMFloquetResidue.source_residue_scalar (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem known_signed_value : ((1/2:ℂ)/(-2*1*1))= -1/4 := by norm_num

theorem wrong_sign_rejected : ((1/2:ℂ)/(-2*1*1))≠ (3-1/3)/(2*1*((3-1/3)*2*1)) := by norm_num

theorem missing_two_rejected : ((1/2:ℂ)/(-2*1*1))≠ -(3-1/3)/(1*((3-1/3)*2*1)) := by norm_num

theorem missing_s_rejected : ((1/2:ℂ)/(-2*3*1))≠ -(3-1/3)/(2*((3-1/3)*2*1)) := by norm_num

theorem inverse_derivative_jacobian_rejected : Complex.I*(-1/4:ℂ)≠ -Complex.I*(-1/4:ℂ) := by
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem resonance_gap_zero : gap 0=0 := by simp [gap]

theorem root_only_reciprocal_control :
    ((2:ℂ)*(1/2)=1) ∧ ((2:ℂ)*(3/4)≠1) := by norm_num

end RWZ.QNMFloquetResiduePhysical.Controls
