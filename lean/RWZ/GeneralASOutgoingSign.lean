import RWZ.GeneralASOutgoingIdentification

namespace RWZ

theorem as_actual_index_even (ell : ℕ) : Even (removableASIndex ell) := by
  refine ⟨4*(ell+2).choose 4,?_⟩
  dsimp [removableASIndex]
  omega

theorem as_even_power_identity (N : ℕ) (hN : 2 ≤ N) (heven : Even N) :
    (N:ℝ)*(-(N:ℝ))^(N-1)= -(N:ℝ)^N := by
  have he := heven.neg_pow (N:ℝ)
  have hp : (-(N:ℝ))^N=(-(N:ℝ))^(N-1)*(-(N:ℝ)) := by
    rw [← pow_succ]; congr 1; omega
  rw [hp] at he
  linear_combination -he

/-- Exact all-even-index coefficient, derived from the finite polynomial
identity. The sign is not extrapolated from a finite list of multipoles. -/
theorem as_horizon_factor_explicit {b : ℝ} (hb : 0 < b) (N : ℕ)
    (hN : 2 ≤ N) (heven : Even N) :
    asHorizonFactor b N= -(3*((N-1).factorial:ℝ))/
      ((N:ℝ)^N*b^2*(b+3)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hf : ((N-1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N-1)
  have hp := as_even_power_identity N hN heven
  have hi : asHorizonFactor b N=asOutgoingDelta b*((N-1).factorial:ℝ)/
      ((N:ℝ)*(-(N:ℝ))^(N-1)) := by
    dsimp [asHorizonFactor,asExpCoefficient]
    field_simp
    <;> ring
  rw [hi,hp]
  dsimp [asOutgoingDelta]
  field_simp
  <;> ring

theorem as_horizon_factor_negative {b : ℝ} (hb : 0 < b) (N : ℕ)
    (hN : 2 ≤ N) (heven : Even N) : asHorizonFactor b N < 0 := by
  rw [as_horizon_factor_explicit hb N hN heven]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hf : 0 < ((N-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (N-1)
  apply div_neg_of_neg_of_pos
  · nlinarith
  · positivity

theorem as_integer_ell_omega_one_negative (ell : ℕ) (hell : 2 ≤ ell) :
    asOmega (multipoleL ell) (removableASIndex ell) 1 < 0 := by
  have hL := multipole_L_bound ell hell
  rw [as_omega_one_factor hL _ (as_actual_index_ge_two ell hell) (as_actual_index_relation ell)]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (as_horizon_factor_negative (by linarith) _ (as_actual_index_ge_two ell hell) (as_actual_index_even ell))

theorem as_integer_ell_omega_one_nonzero (ell : ℕ) (hell : 2 ≤ ell) :
    asOmega (multipoleL ell) (removableASIndex ell) 1 ≠ 0 :=
  (as_integer_ell_omega_one_negative ell hell).ne

theorem as_integer_ell_omega_one_explicit (ell : ℕ) (hell : 2 ≤ ell) :
    asOmega (multipoleL ell) (removableASIndex ell) 1 =
      -(3*((removableASIndex ell-1).factorial:ℝ)*Real.exp (removableASIndex ell:ℝ))/
        ((removableASIndex ell:ℝ)^removableASIndex ell*(multipoleL ell-2)^2*(multipoleL ell+1)) := by
  have hL := multipole_L_bound ell hell
  rw [as_omega_one_factor hL _ (as_actual_index_ge_two ell hell) (as_actual_index_relation ell),
    as_horizon_factor_explicit (by linarith : 0<multipoleL ell-2) _
      (as_actual_index_ge_two ell hell) (as_actual_index_even ell)]
  ring

end RWZ
