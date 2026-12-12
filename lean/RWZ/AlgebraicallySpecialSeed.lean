import RWZ.Darboux

/-! The actual algebraically special Darboux seed on the real exterior.
This auxiliary solution is not identified with the continued IN solution:
the lower-half-plane leading boundary wave alone does not select that
solution. The physical lateral selection remains a separate obligation. -/
namespace RWZ

noncomputable def specialXi (L X : ℝ) : ℝ :=
  (L-2+3*exteriorZ X)*Real.exp (-darbouxGamma L*X)

theorem special_xi_positive {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    0 < specialXi L X :=
  mul_pos (darboux_denominator_positive hL (exterior_z_mem X).1) (Real.exp_pos _)

/-- Exact annihilation by the actual physical Darboux operator. -/
theorem special_xi_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (specialXi L)
      (-darbouxU L (exteriorZ X)*specialXi L X) X := by
  have hd : L-2+3*exteriorZ X ≠ 0 :=
    ne_of_gt (darboux_denominator_positive hL (exterior_z_mem X).1)
  have h := (((exterior_z_derivative X).const_mul 3).const_add (L-2)).mul
    (((hasDerivAt_id X).const_mul (-darbouxGamma L)).exp)
  convert h using 1
  unfold specialXi darbouxU
  field_simp [hd]
  <;> ring

/-- The exact RW equation at k=±i gamma, without a desired ODE premise. -/
theorem special_xi_equation {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (deriv (specialXi L))
      ((physicalRW L X+(darbouxGamma L)^2)*specialXi L X) X := by
  have he : deriv (specialXi L) =
      (fun x => -darbouxU L (exteriorZ x)*specialXi L x) := by
    funext x
    exact (special_xi_derivative hL x).deriv
  rw [he]
  have h := ((physical_darboux_derivative hL X).neg).mul (special_xi_derivative hL X)
  convert h using 1
  have hf := (physical_darboux_factorization hL X).1
  rw [(physical_darboux_derivative hL X).deriv] at hf
  rw [hf]
  ring

end RWZ
