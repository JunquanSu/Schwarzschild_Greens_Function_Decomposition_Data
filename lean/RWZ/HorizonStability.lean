import RWZ.HorizonPerturbation

namespace RWZ
open Real Finset

/-- Sum of the forced finite-recurrence errors, H8 equation (19). -/
theorem horizon_forced_sum {N : ℕ} {d E : ℕ → ℂ} {A K : ℝ} {α : ℂ}
    (hN : 2 ≤ N) (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : ‖α‖ = A)
    (hE : ∀ m, 1 ≤ m → m < N → ‖E m‖ ≤ K*sqrt (m:ℝ))
    (hrec : ∀ m, 0 < m → m < N → (m:ℂ)*((N:ℂ)-m)*d m =
      -(E m+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℂ)*d l)) :
    (∑ l ∈ Ico 1 N, ((N:ℝ)-l)*‖d l‖) ≤ 2*K*exp A*sqrt (N:ℝ) := by
  let u : ℕ → ℝ := fun n => ((N:ℝ)-(n+1))*‖d (n+1)‖
  let s : ℕ → ℝ := fun n => ∑ i ∈ range n, u i
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
      ‖α*(j:ℂ)‖ ≤ A*(j:ℝ) := by simp [norm_mul,hα]
  have hstep (n : ℕ) (hn : n < N-1) :
      s (n+1) ≤ (1+A/N)*s n+K/sqrt ((n:ℝ)+1) := by
    have hn' : n+1 < N := by omega
    have hp := horizon_forced_prefix_bound (show 0 < n+1 by omega) hn' hA
      (hE (n+1) (by omega) hn') hw (hrec (n+1) (by omega) hn')
    have hp' : u n ≤ K/sqrt ((n:ℝ)+1)+(A/N)*s n := by
      simpa [u,s,Finset.sum_Ico_eq_sum_range,Nat.add_comm,Nat.cast_add,Nat.cast_one] using hp
    dsimp [s]
    rw [sum_range_succ]
    dsimp [s] at hp'
    nlinarith
  have hMN : ((N-1:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hh := cumulative_inverse_sqrt (N-1) hA hN0 hK hMN (by simp [s]) hstep
  have hs : s (N-1) = ∑ l ∈ Ico 1 N, ((N:ℝ)-l)*‖d l‖ := by
    simp [s,u,Finset.sum_Ico_eq_sum_range,Nat.add_comm,Nat.cast_add,Nat.cast_one]
  rw [hs] at hh
  apply hh.trans
  have hsq : sqrt ((N-1:ℕ):ℝ) ≤ sqrt (N:ℝ) := sqrt_le_sqrt hMN
  exact mul_le_mul_of_nonneg_left hsq (by positivity)
end RWZ
