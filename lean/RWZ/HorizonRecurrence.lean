import RWZ.HorizonSqrt

namespace RWZ
open Real Finset

/-- The finite signed convolution of H8 (15), with b0 separated, implies its
stable prefix inequality. The recurrence is an exact equation, not a desired
bound passed as a hypothesis. No positivity of complex w or b is needed. -/
theorem horizon_prefix_bound {N m : ℕ} {w b : ℕ → ℂ} {B : ℝ}
    (hm : 0 < m) (hmN : m < N) (hB : 0 ≤ B)
    (hw : ∀ j, 1 ≤ j → j ≤ N → ‖w j‖ ≤ B*(j:ℝ))
    (hrec : (m:ℂ)*((N:ℂ)-m)*b m =
      -(w m+∑ l ∈ Ico 1 m, w (m-l)*b l)) :
    ((N:ℝ)-m)*‖b m‖ ≤ B+(B/N)*∑ l ∈ Ico 1 m, ((N:ℝ)-l)*‖b l‖ := by
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast lt_trans hm hmN
  have hNm : 0 ≤ (N:ℝ)-(m:ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmN.le)
  have hdiv : ‖(N:ℂ)-(m:ℂ)‖ = (N:ℝ)-(m:ℝ) := by
    rw [← Complex.ofReal_natCast N,← Complex.ofReal_natCast m,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hNm]
  have hbase : (m:ℝ)*(((N:ℝ)-m)*‖b m‖) ≤
      ‖w m‖+∑ l ∈ Ico 1 m, ‖w (m-l)‖*‖b l‖ := by
    calc
      _ = ‖(m:ℂ)*((N:ℂ)-m)*b m‖ := by rw [norm_mul,norm_mul,Complex.norm_natCast,hdiv]; ring
      _ = ‖w m+∑ l ∈ Ico 1 m, w (m-l)*b l‖ := by rw [hrec,norm_neg]
      _ ≤ ‖w m‖+‖∑ l ∈ Ico 1 m, w (m-l)*b l‖ := norm_add_le _ _
      _ ≤ ‖w m‖+∑ l ∈ Ico 1 m, ‖w (m-l)‖*‖b l‖ := by
        apply add_le_add_left
        simpa only [norm_mul] using norm_sum_le (Ico 1 m) (fun l => w (m-l)*b l)
  have hterms : (∑ l ∈ Ico 1 m, ‖w (m-l)‖*‖b l‖) ≤
      (B/N)*(m:ℝ)*∑ l ∈ Ico 1 m, ((N:ℝ)-l)*‖b l‖ := by
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    rcases mem_Ico.mp hl with ⟨hl1,hlm⟩
    have hdiff : 1 ≤ m-l := Nat.sub_pos_of_lt hlm
    have hw' := hw (m-l) hdiff (le_trans (Nat.sub_le _ _) hmN.le)
    rw [Nat.cast_sub hlm.le] at hw'
    have hker : ((m:ℝ)-l)*(N:ℝ) ≤ (m:ℝ)*((N:ℝ)-l) := by
      have hNl : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hmN.le
      have hl0 : 0 ≤ (l:ℝ) := Nat.cast_nonneg l
      nlinarith
    have hk : B*((m:ℝ)-l) ≤ (B/N)*(m:ℝ)*((N:ℝ)-l) := by
      have hh := mul_le_mul_of_nonneg_left hker hB
      calc
        _ ≤ (B*(m:ℝ)*((N:ℝ)-l))/N := (le_div_iff₀ hN0).mpr (by nlinarith)
        _ = _ := by ring
    calc
      _ ≤ (B*((m:ℝ)-l))*‖b l‖ := mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
      _ ≤ ((B/N)*(m:ℝ)*((N:ℝ)-l))*‖b l‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ = _ := by ring
  have hb0 := hw m hm (hmN.le)
  have hh := hbase.trans (add_le_add hb0 hterms)
  apply (mul_le_mul_left hm0).mp
  nlinarith
/-- Full uniform finite-envelope bound (H8 (16)) from the exact complex
recurrence and the primitive potential-coefficient bound. -/
theorem horizon_envelope_uniform {N : ℕ} {w b : ℕ → ℂ} {B : ℝ}
    (hN : 2 ≤ N) (hB : 0 ≤ B)
    (hw : ∀ j, 1 ≤ j → j ≤ N → ‖w j‖ ≤ B*(j:ℝ))
    (hrec : ∀ m, 0 < m → m < N → (m:ℂ)*((N:ℂ)-m)*b m =
      -(w m+∑ l ∈ Ico 1 m, w (m-l)*b l)) :
    ∀ m, 0 < m → m < N → ((N:ℝ)-m)*‖b m‖ ≤ B*exp B := by
  let u : ℕ → ℝ := fun n => ((N:ℝ)-(n+1))*‖b (n+1)‖
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hu (n : ℕ) (hn : n < N-1) : u n ≤ B+(B/N)*∑ i ∈ range n, u i := by
    have hn' : n+1 < N := by omega
    have hp := horizon_prefix_bound (show 0 < n+1 by omega) hn' hB hw (hrec (n+1) (by omega) hn')
    simpa [u,Finset.sum_Ico_eq_sum_range,Nat.add_comm,Nat.cast_add,Nat.cast_one] using hp
  intro m hm hmN
  have hpow := prefix_gronwall_finite (N-1) (div_nonneg hB hN0.le) hu (m-1) (by omega)
  have hmn : ((m-1:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast (show m-1 ≤ N by omega)
  have hh := hpow.trans (mul_le_mul_of_nonneg_left (finite_growth_factor hB hN0 (m-1) hmn) hB)
  have hcast : ((m-1:ℕ):ℝ)+1 = (m:ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  simpa [u,Nat.sub_add_cancel hm,hcast] using hh

/-- Forced version used after subtracting the exact model recurrence. -/
theorem horizon_forced_prefix_bound {N m : ℕ} {w b : ℕ → ℂ} {B K : ℝ} {e : ℂ}
    (hm : 0 < m) (hmN : m < N) (hB : 0 ≤ B) (hE : ‖e‖ ≤ K*sqrt (m:ℝ))
    (hw : ∀ j, 1 ≤ j → j ≤ N → ‖w j‖ ≤ B*(j:ℝ))
    (hrec : (m:ℂ)*((N:ℂ)-m)*b m =
      -(e+∑ l ∈ Ico 1 m, w (m-l)*b l)) :
    ((N:ℝ)-m)*‖b m‖ ≤ K/sqrt (m:ℝ)+(B/N)*∑ l ∈ Ico 1 m, ((N:ℝ)-l)*‖b l‖ := by
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast lt_trans hm hmN
  have hNm : 0 ≤ (N:ℝ)-(m:ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmN.le)
  have hdiv : ‖(N:ℂ)-(m:ℂ)‖ = (N:ℝ)-(m:ℝ) := by
    rw [← Complex.ofReal_natCast N,← Complex.ofReal_natCast m,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hNm]
  have hbase : (m:ℝ)*(((N:ℝ)-m)*‖b m‖) ≤
      ‖e‖+∑ l ∈ Ico 1 m, ‖w (m-l)‖*‖b l‖ := by
    calc
      _ = ‖(m:ℂ)*((N:ℂ)-m)*b m‖ := by rw [norm_mul,norm_mul,Complex.norm_natCast,hdiv]; ring
      _ = ‖e+∑ l ∈ Ico 1 m, w (m-l)*b l‖ := by rw [hrec,norm_neg]
      _ ≤ ‖e‖+‖∑ l ∈ Ico 1 m, w (m-l)*b l‖ := norm_add_le _ _
      _ ≤ ‖e‖+∑ l ∈ Ico 1 m, ‖w (m-l)‖*‖b l‖ := by
        apply add_le_add_left
        simpa only [norm_mul] using norm_sum_le (Ico 1 m) (fun l => w (m-l)*b l)
  have hterms : (∑ l ∈ Ico 1 m, ‖w (m-l)‖*‖b l‖) ≤
      (B/N)*(m:ℝ)*∑ l ∈ Ico 1 m, ((N:ℝ)-l)*‖b l‖ := by
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    rcases mem_Ico.mp hl with ⟨hl1,hlm⟩
    have hdiff : 1 ≤ m-l := Nat.sub_pos_of_lt hlm
    have hw' := hw (m-l) hdiff (le_trans (Nat.sub_le _ _) hmN.le)
    rw [Nat.cast_sub hlm.le] at hw'
    have hker : ((m:ℝ)-l)*(N:ℝ) ≤ (m:ℝ)*((N:ℝ)-l) := by
      have hNl : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hmN.le
      have hl0 : 0 ≤ (l:ℝ) := Nat.cast_nonneg l
      nlinarith
    have hk : B*((m:ℝ)-l) ≤ (B/N)*(m:ℝ)*((N:ℝ)-l) := by
      have hh := mul_le_mul_of_nonneg_left hker hB
      calc
        _ ≤ (B*(m:ℝ)*((N:ℝ)-l))/N := (le_div_iff₀ hN0).mpr (by nlinarith)
        _ = _ := by ring
    calc
      _ ≤ (B*((m:ℝ)-l))*‖b l‖ := mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
      _ ≤ ((B/N)*(m:ℝ)*((N:ℝ)-l))*‖b l‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ = _ := by ring
  have hh := hbase.trans (add_le_add hE hterms)
  have hs : 0 < sqrt (m:ℝ) := sqrt_pos.mpr hm0
  have hsq := sq_sqrt hm0.le
  have he : (m:ℝ)*(K/sqrt (m:ℝ)) = K*sqrt (m:ℝ) := by
    rw [←mul_div_assoc]
    apply (div_eq_iff hs.ne').mpr
    calc
      (m:ℝ)*K = K*(sqrt (m:ℝ))^2 := by rw [hsq]; ring
      _ = _ := by ring
  apply (mul_le_mul_left hm0).mp
  nlinarith
end RWZ
