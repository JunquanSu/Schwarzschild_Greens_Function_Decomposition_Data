import RWZ.GeneralASOutgoingSelection

/-! Arithmetic of the printed candidate, NOT its identification with CH.
No actual CH comparison is inferred from this module alone. -/
namespace RWZ
open Finset

noncomputable def ghcExpTerm (N j : ℕ) : ℝ := (N:ℝ)^j/(j.factorial:ℝ)
noncomputable def ghcExpSum (N : ℕ) : ℝ := ∑ j ∈ range (N-1), ghcExpTerm N j
noncomputable def ghcPrintedCH (ell : ℕ) : ℝ :=
  -((9*(removableASIndex ell:ℝ)/2)*ghcExpSum (removableASIndex ell)+
    3*(multipoleL ell+1)*(removableASIndex ell:ℝ)^removableASIndex ell/
      ((removableASIndex ell-1).factorial:ℝ))/Real.exp (removableASIndex ell:ℝ)

theorem ghc_exp_term_succ (N j : ℕ) :
    ghcExpTerm N (j+1)=ghcExpTerm N j*(N:ℝ)/(j+1:ℝ) := by
  simp only [ghcExpTerm,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  <;> ring
  <;> simp

theorem ghc_exp_term_succ_le (N j : ℕ) (hj : j<N) :
    ghcExpTerm N j≤ghcExpTerm N (j+1) := by
  rw [ghc_exp_term_succ]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(j+1:ℝ))).mpr
  have hnj : (j+1:ℝ)≤(N:ℝ) := by exact_mod_cast hj
  have ht : 0≤ghcExpTerm N j := by dsimp [ghcExpTerm]; positivity
  exact mul_le_mul_of_nonneg_left hnj ht

theorem ghc_exp_term_mono (N j k : ℕ) (hjk : j≤k) (hk : k<N) :
    ghcExpTerm N j≤ghcExpTerm N k := by
  revert hk
  induction k,hjk using Nat.le_induction with
  | base => intro hk; rfl
  | succ k hjk ih =>
    intro hk
    exact (ih (by omega)).trans (ghc_exp_term_succ_le N k (by omega))

/-- A deliberately elementary bound, sufficient for ell>=3. It avoids
Stirling estimates entirely by comparing each finite exponential term. -/
theorem ghc_exp_sum_bound (N : ℕ) (hN : 2≤N) :
    ghcExpSum N < (N:ℝ)^N/((N-1).factorial:ℝ) := by
  have hn : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ht : 0<ghcExpTerm N (N-1) := by dsimp [ghcExpTerm]; positivity
  have hs : ghcExpSum N≤((N-1:ℕ):ℝ)*ghcExpTerm N (N-1) := by
    dsimp [ghcExpSum]
    calc
      _ ≤ ∑ j ∈ range (N-1), ghcExpTerm N (N-1) := by
        apply sum_le_sum
        intro j hj
        exact ghc_exp_term_mono N j (N-1) (by have := mem_range.mp hj; omega) (by omega)
      _ = _ := by simp
  have hm : ((N-1:ℕ):ℝ)<(N:ℝ) := by exact_mod_cast (show N-1<N by omega)
  have he : (N:ℝ)*ghcExpTerm N (N-1)=(N:ℝ)^N/((N-1).factorial:ℝ) := by
    dsimp [ghcExpTerm]
    rw [←mul_div_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤N)]
  exact (hs.trans_lt (mul_lt_mul_of_pos_right hm ht)).trans_eq he

theorem ghc_large_b_comparison {b : ℝ} (hb : 10≤b) :
    9*(b*(b+2)/3)/2+3*(b+3)<b^2*(b+3)/3 := by
  have hsq : 100≤b^2 := by nlinarith
  have hc : 10*b^2≤b^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg b)]
  nlinarith

theorem ghc_printed_ch_negative (ell : ℕ) (hell : 2≤ell) : ghcPrintedCH ell<0 := by
  have hn : (0:ℝ)<(removableASIndex ell:ℝ) := by
    exact_mod_cast removable_as_index_positive ell hell
  have hL := multipole_L_bound ell hell
  have hs : 0≤ghcExpSum (removableASIndex ell) := by
    apply sum_nonneg
    intro j hj
    dsimp [ghcExpTerm]
    positivity
  dsimp [ghcPrintedCH]
  apply div_neg_of_neg_of_pos _ (Real.exp_pos _)
  have hp : 0<3*(multipoleL ell+1)*(removableASIndex ell:ℝ)^removableASIndex ell/
      ((removableASIndex ell-1).factorial:ℝ) := by positivity
  nlinarith

/-- Candidate comparison only: identification with the actual selector is
the separate inverse-jet coefficient obligation. -/
theorem ghc_co_lt_printed_ch_large (ell : ℕ) (hell : 3≤ell) :
    asOutgoingCO ell<ghcPrintedCH ell := by
  have hell2 : 2≤ell := by omega
  have hL : 12≤multipoleL ell := by
    have he : (3:ℝ)≤(ell:ℝ) := by exact_mod_cast hell
    dsimp [multipoleL]
    nlinarith
  have hn : (0:ℝ)<(removableASIndex ell:ℝ) := by
    exact_mod_cast removable_as_index_positive ell hell2
  have hf : (0:ℝ)<((removableASIndex ell-1).factorial:ℝ) := by positivity
  have hs := ghc_exp_sum_bound _ (as_actual_index_ge_two ell hell2)
  have hb := ghc_large_b_comparison (b:=multipoleL ell-2) (by linarith)
  have hi := as_actual_index_relation ell
  have hir : (removableASIndex ell:ℝ)=(multipoleL ell-2)*(multipoleL ell)/3 := by
    nlinarith
  have hb' : 9*(removableASIndex ell:ℝ)/2+3*(multipoleL ell+1)<
      (multipoleL ell-2)^2*(multipoleL ell+1)/3 := by nlinarith [hb,hi]
  have he : (0:ℝ)<Real.exp (removableASIndex ell:ℝ) := Real.exp_pos _
  rw [as_outgoing_co_explicit ell hell2,ghcPrintedCH]
  rw [show 3*((removableASIndex ell-1).factorial:ℝ)*Real.exp (removableASIndex ell:ℝ)=
    (3*((removableASIndex ell-1).factorial:ℝ))*Real.exp (removableASIndex ell:ℝ) by ring,
    div_mul_eq_div_div]
  apply (div_lt_div_iff_of_pos_right he).mpr
  have ht : (0:ℝ)<(removableASIndex ell:ℝ)^removableASIndex ell/
    ((removableASIndex ell-1).factorial:ℝ) := by positivity
  have hc := mul_lt_mul_of_pos_left hb' ht
  have hsum := mul_lt_mul_of_pos_left hs (show (0:ℝ)<9*(removableASIndex ell:ℝ)/2 by positivity)
  have htot : 9*(removableASIndex ell:ℝ)/2*ghcExpSum (removableASIndex ell)+
      3*(multipoleL ell+1)*((removableASIndex ell:ℝ)^removableASIndex ell/
        ((removableASIndex ell-1).factorial:ℝ)) <
      ((removableASIndex ell:ℝ)^removableASIndex ell/((removableASIndex ell-1).factorial:ℝ))*
        ((multipoleL ell-2)^2*(multipoleL ell+1)/3) := by nlinarith only [hc,hsum]
  convert neg_lt_neg htot using 1 <;> field_simp [hf.ne'] <;> ring

end RWZ
