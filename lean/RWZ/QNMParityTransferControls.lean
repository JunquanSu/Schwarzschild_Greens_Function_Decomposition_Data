import RWZ.QNMParityTransfer

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- Actual ell2 BOTH nonzero spatial signs, with no supplied pole/error. -/
theorem control_actual_ell2 : ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
    ZResidueFacts 2 (by decide) n (-1) 2 C :=
  actual_z_all_positions_ready 2 (by decide) (by norm_num) (by norm_num)

theorem control_known_reflection : ((4:ℂ)-(-8-Complex.I))/(4+(-8-Complex.I))≠1 := by
  intro h
  have he := (div_eq_iff (by norm_num [Complex.ext_iff] : (4+(-8-Complex.I):ℂ)≠0)).mp h
  have hi := congrArg Complex.im he
  norm_num at hi

theorem control_wrong_AS_guard : gamma 2+(-4:ℂ)=0 := by norm_num [gamma,darbouxGamma,multipoleL]

theorem control_root_special_guards (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n → gamma ell+sPole ell hell n≠0 ∧ gamma ell-sPole ell hell n≠0 := by
  obtain ⟨N0,hR⟩ := actual_z_simple_poles ell hell
  exact ⟨N0,fun n hn=>⟨(hR n hn).gamma_plus,(hR n hn).gamma_minus⟩⟩

/-- Exact leading Darboux map requires BOTH actual RW rows. -/
theorem control_wrong_row_value : (-((1,-1):RadialState).2,-((1,-1):RadialState).1)≠((-1,1):RadialState) := by
  norm_num [Prod.ext_iff,Complex.ext_iff]

theorem control_same_side_sign :
    zLeading 0 (-1) (-2)= -QNMResidueAllPositions.leading 0 (-1) (-2) ∧
    zLeading 0 1 2= -QNMResidueAllPositions.leading 0 1 2 := by
  norm_num [zLeading,spatialSign]

theorem control_cross_sign (n : ℕ) :
    zLeading n (-1) 2=QNMResidueAllPositions.leading n (-1) 2 := by
  norm_num [zLeading,spatialSign]

theorem control_source_Jacobian (r : ℂ) : (-Complex.I)*(Complex.I*r)=r := by
  calc
    _ = (-Complex.I*Complex.I)*r := by ring
    _ = r := by simp

theorem control_missing_source_factor : ((4:ℂ)^2-(-8-Complex.I)^2)≠1 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.mul_im,Complex.mul_re,pow_two] at hi

theorem control_paired_leading_cancel : Complex.I≠0 ∧ Complex.I+conj Complex.I=0 := by simp

end RWZ.QNMParityTransfer
