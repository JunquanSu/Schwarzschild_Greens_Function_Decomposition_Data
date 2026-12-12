import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RWZ.HorizonObstructionLeaver

noncomputable def alpha (N n : ℕ) : ℝ :=
  ((n:ℝ)+1)*((n:ℝ)+1-(N:ℝ))

noncomputable def diagonal (N n : ℕ) : ℝ :=
  2*((N:ℝ)-(n:ℝ))*((N:ℝ)-(n:ℝ)-1)-3

noncomputable def gamma (N n : ℕ) : ℝ :=
  ((n:ℝ)-(N:ℝ))^2-4

/-- Exact tridiagonal continuant of the finite resonant Leaver recurrence. -/
noncomputable def determinant (N : ℕ) (L : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => L+diagonal N 0
  | m+2 => (L+diagonal N (m+1))*determinant N L (m+1)-
    alpha N m*gamma N (m+1)*determinant N L m

theorem diagonal_positive {N n : ℕ} (hn : n+3≤N) : 0<diagonal N n := by
  have h : (n:ℝ)+3≤(N:ℝ) := by exact_mod_cast hn
  dsimp [diagonal]
  nlinarith

theorem alpha_negative {N n : ℕ} (hn : n+1<N) : alpha N n<0 := by
  have h : (n:ℝ)+1<(N:ℝ) := by exact_mod_cast hn
  dsimp [alpha]
  have hp : 0<(n:ℝ)+1 := by positivity
  exact mul_neg_of_pos_of_neg hp (by linarith)

theorem gamma_positive {N n : ℕ} (hn : n+3≤N) : 0<gamma N n := by
  have h : (n:ℝ)+3≤(N:ℝ) := by exact_mod_cast hn
  dsimp [gamma]
  nlinarith

/-- The upper (N-2)-block is positive for every real L>=0. -/
theorem top_determinant_positive {N m : ℕ} {L : ℝ} (hL : 0≤L)
    (hm : m+2≤N) : 0<determinant N L m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [determinant]
  | one =>
    rw [determinant]
    have h := diagonal_positive (N:=N) (n:=0) (by omega)
    linarith
  | more m ih0 ih1 =>
    rw [determinant]
    have h0 := ih0 (by omega)
    have h1 := ih1 (by omega)
    have hd := diagonal_positive (N:=N) (n:=m+1) (by omega)
    have ha := alpha_negative (N:=N) (n:=m) (by omega)
    have hg := gamma_positive (N:=N) (n:=m+1) (by omega)
    have hp : 0<(L+diagonal N (m+1))*determinant N L (m+1) :=
      mul_pos (by linarith) h1
    have hn : alpha N m*gamma N (m+1)*determinant N L m<0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hg) h0
    linarith

theorem boundary_step (n : ℕ) (L : ℝ) :
    determinant (n+2) L (n+1)=(L+1)*determinant (n+2) L n := by
  cases n with
  | zero => norm_num [determinant,diagonal]
  | succ n =>
    rw [show n+1+1=n+2 by omega,determinant]
    simp only [diagonal,alpha,gamma,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

/-- The final two-by-two block is exactly the AS factor, for ALL N>=2. -/
theorem determinant_AS_factorization (n : ℕ) (L : ℝ) :
    determinant (n+2) L (n+2)=
      (L^2-2*L-3*((n:ℝ)+2))*determinant (n+2) L n := by
  rw [determinant,boundary_step]
  simp only [diagonal,alpha,gamma,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

end RWZ.HorizonObstructionLeaver
