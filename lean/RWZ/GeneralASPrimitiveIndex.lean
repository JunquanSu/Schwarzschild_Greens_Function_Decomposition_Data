import RWZ.GeneralASPrimitiveFinite
import RWZ.SpecialFrequencyRemovableEll

namespace RWZ
open Polynomial

noncomputable def asPole (L : ℝ) : ℝ := -3/(L-2)
noncomputable def asNumerator (N : ℕ) : ℝ[X] := (X-1)^(N-1)*X^3

theorem as_actual_index_relation (ell : ℕ) :
    3*(removableASIndex ell:ℝ) = multipoleL ell*(multipoleL ell-2) := by
  rw [removable_as_index_frequency,darbouxGamma]
  ring

theorem as_actual_index_ge_two (ell : ℕ) (hell : 2 ≤ ell) :
    2 ≤ removableASIndex ell := by
  have h := Nat.choose_pos (show 4 ≤ ell+2 by omega)
  dsimp [removableASIndex]
  omega

theorem as_numerator_derivative (N : ℕ) (hN : 2 ≤ N) :
    derivative (asNumerator N) =
      C ((N-1:ℕ):ℝ)*(X-1)^(N-2)*X^3+(X-1)^(N-1)*C 3*X^2 := by
  simp [asNumerator,derivative_mul,derivative_pow,show N-1-1=N-2 by omega]
  ring

theorem as_vanished_residue {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) :
    (derivative (asNumerator N)).eval (asPole L)+
      (N:ℝ)*(asNumerator N).eval (asPole L) = 0 := by
  have hb : L-2 ≠ 0 := by linarith
  have hn : ((N-1:ℕ):ℝ) = (N:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp : (asPole L-1)^(N-1) = (asPole L-1)^(N-2)*(asPole L-1) := by
    rw [← pow_succ]; congr 1; omega
  rw [as_numerator_derivative N hN]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_one,asNumerator]
  rw [hp,hn]
  have hz : ((N:ℝ)-1)*asPole L+3*(asPole L-1)+
      (N:ℝ)*asPole L*(asPole L-1) = 0 := by
    dsimp [asPole]
    field_simp
    nlinarith [hfreq]
  linear_combination (asPole L-1)^(N-2)*asPole L^2*hz

theorem as_actual_vanished_residue (ell : ℕ) (hell : 2 ≤ ell) :
    (derivative (asNumerator (removableASIndex ell))).eval (asPole (multipoleL ell))+
      (removableASIndex ell:ℝ)*(asNumerator (removableASIndex ell)).eval
        (asPole (multipoleL ell)) = 0 :=
  as_vanished_residue (multipole_L_bound ell hell) _
    (as_actual_index_ge_two ell hell) (as_actual_index_relation ell)

end RWZ
