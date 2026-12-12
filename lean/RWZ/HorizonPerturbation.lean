import RWZ.HorizonRecurrence

namespace RWZ
open Real Finset

/-- The H8 coefficient perturbation convolution, uniform through m=N.
Only primitive coefficient and already-derived envelope bounds are premises. -/
theorem horizon_perturbation_convolution {N m : ℕ} {δ b : ℕ → ℂ} {C D : ℝ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hδ : ∀ j, 1 ≤ j → j ≤ N → ‖δ j‖ ≤ C*sqrt (j:ℝ))
    (hb : ∀ l, 1 ≤ l → l < N → ((N:ℝ)-l)*‖b l‖ ≤ D) :
    ‖δ m+∑ l ∈ Ico 1 m, δ (m-l)*b l‖ ≤ C*(1+2*D)*sqrt (m:ℝ) := by
  have hterms : (∑ l ∈ Ico 1 m, ‖δ (m-l)*b l‖) ≤
      C*D*∑ l ∈ Ico 1 m, 1/sqrt ((m-l:ℕ):ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    rcases mem_Ico.mp hl with ⟨hl1,hlm⟩
    have hk : 1 ≤ m-l := Nat.sub_pos_of_lt hlm
    have hk0 : 0 < ((m-l:ℕ):ℝ) := by exact_mod_cast hk
    have hs : 0 < sqrt ((m-l:ℕ):ℝ) := sqrt_pos.mpr hk0
    have hsq := sq_sqrt hk0.le
    have hbl := hb l hl1 (lt_of_lt_of_le hlm hmN)
    have hweight : ((m-l:ℕ):ℝ)*‖b l‖ ≤ D := by
      rw [Nat.cast_sub hlm.le]
      apply (mul_le_mul_of_nonneg_right (show (m:ℝ)-(l:ℝ) ≤ (N:ℝ)-(l:ℝ) by have hh : (m:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hmN; linarith) (norm_nonneg _)).trans hbl
    have hprod : sqrt ((m-l:ℕ):ℝ)*‖b l‖ ≤ D/sqrt ((m-l:ℕ):ℝ) := by
      apply (le_div_iff₀ hs).mpr
      nlinarith
    have hdel := hδ (m-l) hk (le_trans (Nat.sub_le _ _) hmN)
    rw [norm_mul]
    calc
      _ ≤ (C*sqrt ((m-l:ℕ):ℝ))*‖b l‖ := mul_le_mul_of_nonneg_right hdel (norm_nonneg _)
      _ = C*(sqrt ((m-l:ℕ):ℝ)*‖b l‖) := by ring
      _ ≤ C*(D/sqrt ((m-l:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hprod hC
      _ = _ := by ring
  have hreflect : (∑ l ∈ Ico 1 m, 1/sqrt ((m-l:ℕ):ℝ)) =
      ∑ l ∈ Ico 1 m, 1/sqrt (l:ℝ) := by
    simpa using (sum_Ico_reflect (fun l : ℕ => 1/sqrt (l:ℝ)) 1 (m := m) (n := m) (by omega))
  have hsum : (∑ l ∈ Ico 1 m, 1/sqrt (l:ℝ)) ≤ 2*sqrt (m:ℝ) := by
    calc
      _ ≤ ∑ l ∈ Ico 1 (m+1), 1/sqrt (l:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.le_succ m))
        intro l hl hl'
        positivity
      _ ≤ _ := by simpa [sum_Ico_eq_sum_range,Nat.add_comm,Nat.cast_add,Nat.cast_one] using inverse_sqrt_prefix m
  calc
    _ ≤ ‖δ m‖+‖∑ l ∈ Ico 1 m, δ (m-l)*b l‖ := norm_add_le _ _
    _ ≤ C*sqrt (m:ℝ)+∑ l ∈ Ico 1 m, ‖δ (m-l)*b l‖ :=
      add_le_add (hδ m hm hmN) (norm_sum_le _ _)
    _ ≤ C*sqrt (m:ℝ)+C*D*(2*sqrt (m:ℝ)) :=
      add_le_add_left (hterms.trans (by rw [hreflect]; exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hD))) _
    _ = _ := by ring
end RWZ
