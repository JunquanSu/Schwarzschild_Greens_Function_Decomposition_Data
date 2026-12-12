import RWZ.HorizonHypergeometric
import RWZ.HorizonModel
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace RWZ
open Polynomial PowerSeries

noncomputable def modelRising (β : ℝ) (m : ℕ) : ℝ := (ascPochhammer ℝ m).eval β

theorem model_rising_succ (β : ℝ) (m : ℕ) :
    modelRising β (m+1) = modelRising β m*(β+(m:ℝ)) :=
  ascPochhammer_succ_eval m β

theorem model_rising_shift (β : ℝ) (m : ℕ) :
    modelRising β (m+1) = β*modelRising (β+1) m := by
  simp only [modelRising,ascPochhammer_succ_left,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_one]

theorem model_rising_reflect (n : ℕ) (β : ℝ) :
    modelRising (β-((n:ℝ)+1)) n = (-1:ℝ)^n*modelRising (2-β) n := by
  unfold modelRising
  rw [show β-((n:ℝ)+1) = -((n:ℝ)+1-β) by ring,
    ascPochhammer_eval_neg_eq_descPochhammer,descPochhammer_eval_eq_ascPochhammer]
  congr 2
  ring

/-- Exact finite hypergeometric coefficient formula below resonance.
Every factorial argument and the resonant index are explicit. -/
theorem model_hyper_finite_formula (n m : ℕ) (β : ℝ) (hm : m ≤ n) :
    modelHyperCoeff (n+1) β m =
      (-1:ℝ)^m*modelRising β m*modelRising (β-((n:ℝ)+1)) m*
        ((n-m).factorial:ℝ)/((m.factorial:ℝ)*(n.factorial:ℝ)) := by
  induction m with
  | zero =>
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    simp [modelHyperCoeff,modelRising,hf]
  | succ m ih =>
    have hmn : m < n := by omega
    have hmle : m ≤ n := by omega
    have hd : n-m = n-(m+1)+1 := by omega
    have hf : ((n-m).factorial:ℝ) =
        ((n:ℝ)-(m:ℝ))*((n-(m+1)).factorial:ℝ) := by
      nth_rw 1 [hd]
      rw [Nat.factorial_succ,Nat.cast_mul]
      congr 1
      rw [←hd,Nat.cast_sub hmle]
    rw [modelHyperCoeff,ih hmle,model_rising_succ,model_rising_succ,hf,
      pow_succ,Nat.factorial_succ]
    push_cast
    have hgap : (m:ℝ)+1-((n:ℝ)+1) ≠ 0 := by
      have hmn' : (m:ℝ) < (n:ℝ) := Nat.cast_lt.mpr hmn
      linarith
    have hgap' : (m:ℝ)-(n:ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (Nat.cast_lt.mpr hmn))
    have hmpos : (m:ℝ)+1 ≠ 0 := by positivity
    have hmf : (m.factorial:ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp [hgap,hgap',hmpos,hmf,hnf]
    <;> ring

theorem model_hyper_last_formula (n : ℕ) (β : ℝ) :
    modelHyperCoeff (n+1) β n =
      (-1:ℝ)^n*modelRising β n*modelRising (β-((n:ℝ)+1)) n/(n.factorial:ℝ)^2 := by
  rw [model_hyper_finite_formula n n β (le_refl n)]
  simp only [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one,pow_two]

/-- The half-integer rising factorial is the exact finite factorial input,
proved by induction without a Gamma asymptotic. -/
theorem model_rising_half (n : ℕ) :
    modelRising (1/2) n = ((2*n).factorial:ℝ)/((4:ℝ)^n*(n.factorial:ℝ)) := by
  induction n with
  | zero => simp [modelRising]
  | succ n ih =>
    have he : 2*(n+1) = (2*n+1)+1 := by omega
    rw [model_rising_succ,ih,he,Nat.factorial_succ,Nat.factorial_succ,
      Nat.factorial_succ,pow_succ]
    push_cast
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hp : (4:ℝ)^n ≠ 0 := by positivity
    field_simp [hf,hn,hp]
    <;> ring

theorem model_rising_three_half (n : ℕ) :
    modelRising (3/2) n = (2*(n:ℝ)+1)*modelRising (1/2) n := by
  have hl := model_rising_shift (1/2) n
  have hr := model_rising_succ (1/2) n
  norm_num only at hl hr
  linarith

noncomputable def modelProductResidue (β : ℝ) (N : ℕ) : ℝ :=
  -modelRising β N*modelRising (1-β) N/
    (2*(N.factorial:ℝ)*((N-1).factorial:ℝ))

theorem model_product_z (n : ℕ) : modelProductResidue (1/2) (n+1) = horizonModelZ (n+1) := by
  unfold modelProductResidue horizonModelZ centralFactor
  norm_num only
  rw [model_rising_half]
  have hn : ((n+1).factorial:ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hp : (4:ℝ)^(n+1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hn,hnf,hp]
  <;> ring

theorem model_product_rw (n : ℕ) : modelProductResidue (-1/2) (n+1) = horizonModelRW (n+1) := by
  unfold modelProductResidue horizonModelRW
  norm_num only
  rw [model_rising_shift,model_rising_three_half,model_rising_succ]
  norm_num only
  rw [model_rising_half]
  unfold centralFactor
  rw [Nat.factorial_succ]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hnf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hp : (4:ℝ)^n ≠ 0 := by positivity
  field_simp [hn,hnf,hp]
  <;> ring
end RWZ
