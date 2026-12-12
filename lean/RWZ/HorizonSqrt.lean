import RWZ.FiniteGronwall

namespace RWZ
open Real Finset

/-- H8's finite inverse-square-root sum bound, proved by telescoping. -/
theorem inverse_sqrt_prefix (n : ℕ) :
    (∑ i ∈ range n, 1/sqrt ((i:ℝ)+1)) ≤ 2*sqrt (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
      have hpos : 0 < sqrt ((n:ℝ)+1) := sqrt_pos.mpr (by positivity)
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have hs0 := sq_sqrt hn
      have hs1 := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
      have hstep : 1/sqrt ((n:ℝ)+1) ≤ 2*(sqrt ((n:ℝ)+1)-sqrt (n:ℝ)) := by
        apply (div_le_iff₀ hpos).mpr
        nlinarith [sq_nonneg (sqrt ((n:ℝ)+1)-sqrt (n:ℝ))]
      linarith

/-- Uniform growth factor for the H8 finite recurrence estimates. -/
theorem finite_growth_factor {A N : ℝ} (hA : 0 ≤ A) (hN : 0 < N)
    (n : ℕ) (hn : (n:ℝ) ≤ N) : (1+A/N)^n ≤ exp A := by
  have hbase : 1+A/N ≤ exp (A/N) := by linarith [Real.add_one_le_exp (A/N)]
  have hp : (1+A/N)^n ≤ exp ((A/N)*(n:ℝ)) := by
    rw [mul_comm (A/N),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hbase n
  apply hp.trans (exp_le_exp.mpr ?_)
  have hm := mul_le_mul_of_nonneg_left hn hA
  calc
    (A/N)*(n:ℝ) = (A*(n:ℝ))/N := by ring
    _ ≤ A := (div_le_iff₀ hN).mpr hm

/-- Finite-index version of the inhomogeneous discrete estimate. -/
theorem cumulative_forcing_finite {s f : ℕ → ℝ} {r : ℝ} (K : ℕ)
    (hr : 1 ≤ r) (hf : ∀ n, 0 ≤ f n) (hzero : s 0 = 0)
    (hs : ∀ n, n < K → s (n+1) ≤ r*s n+f n) :
    ∀ n, n ≤ K → s n ≤ r^n*∑ i ∈ range n, f i := by
  intro n
  induction n with
  | zero => intro hn; simp [hzero]
  | succ n ih =>
      intro hn
      have hn' : n < K := Nat.lt_of_succ_le hn
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hn')) (show 0 ≤ r by linarith)
      have hp : 1 ≤ r^(n+1) := one_le_pow₀ hr
      have hf' := mul_le_mul_of_nonneg_right hp (hf n)
      rw [sum_range_succ,pow_succ] at *
      nlinarith [hs n hn']

/-- Quantified O(sqrt N) accumulation used in H8 equation (19). -/
theorem cumulative_inverse_sqrt {s : ℕ → ℝ} {A N K : ℝ} (M : ℕ)
    (hA : 0 ≤ A) (hN : 0 < N) (hK : 0 ≤ K) (hMN : (M:ℝ) ≤ N)
    (hzero : s 0 = 0)
    (hs : ∀ n, n < M → s (n+1) ≤ (1+A/N)*s n+K/sqrt ((n:ℝ)+1)) :
    s M ≤ 2*K*exp A*sqrt (M:ℝ) := by
  have hr : 1 ≤ 1+A/N := le_add_of_nonneg_right (div_nonneg hA hN.le)
  have hf (n : ℕ) : 0 ≤ K/sqrt ((n:ℝ)+1) := by positivity
  have hfirst := cumulative_forcing_finite M hr hf hzero hs M le_rfl
  have hsum : (∑ i ∈ range M, K/sqrt ((i:ℝ)+1)) ≤ K*(2*sqrt (M:ℝ)) := by
    simp_rw [div_eq_mul_inv,← one_div]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (inverse_sqrt_prefix M) hK
  have hpow := finite_growth_factor hA hN M hMN
  have hpow0 : 0 ≤ (1+A/N)^M := by positivity
  have hright : 0 ≤ K*(2*sqrt (M:ℝ)) := by positivity
  calc
    s M ≤ (1+A/N)^M*(∑ i ∈ range M, K/sqrt ((i:ℝ)+1)) := hfirst
    _ ≤ exp A*(K*(2*sqrt (M:ℝ))) := mul_le_mul hpow hsum (Finset.sum_nonneg (fun i _ => hf i)) (Real.exp_pos _).le
    _ = _ := by ring
/-- Finite-domain discrete Gronwall; no hypotheses beyond the target range. -/
theorem prefix_gronwall_finite {u : ℕ → ℝ} {a b : ℝ} (K : ℕ) (hb : 0 ≤ b)
    (hu : ∀ n, n < K → u n ≤ a+b*∑ i ∈ range n, u i) :
    ∀ n, n < K → u n ≤ a*(1+b)^n := by
  have hs : ∀ n, n ≤ K → a+b*∑ i ∈ range n, u i ≤ a*(1+b)^n := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
        intro hn
        have hn' : n < K := Nat.lt_of_succ_le hn
        rw [sum_range_succ,pow_succ]
        have hm := mul_le_mul_of_nonneg_left (hu n hn') hb
        have hm' := mul_le_mul_of_nonneg_left (ih hn'.le) (show 0 ≤ 1+b by linarith)
        nlinarith
  intro n hn
  exact (hu n hn).trans (hs n hn.le)
end RWZ
