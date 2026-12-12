import RWZ.HorizonStability

namespace RWZ
open Real Finset

/-- Exact finite source interfaces with the unit b0 term separated. -/
noncomputable def horizonForcing (δ b : ℕ → ℂ) (m : ℕ) : ℂ :=
  δ m+∑ l ∈ Ico 1 m, δ (m-l)*b l

noncomputable def horizonObstruction (w b : ℕ → ℂ) (N : ℕ) : ℂ :=
  (w N+∑ l ∈ Ico 1 N, w (N-l)*b l)/(2*(N:ℂ))

/-- Subtract signed recurrences before taking norms, as required by H8. -/
theorem horizon_difference_recurrence {N m : ℕ} {α : ℂ} {δ b b0 : ℕ → ℂ}
    (hr : (m:ℂ)*((N:ℂ)-m)*b m =
      -((α*(m:ℂ)+δ m)+∑ l ∈ Ico 1 m, (α*((m-l:ℕ):ℂ)+δ (m-l))*b l))
    (hr0 : (m:ℂ)*((N:ℂ)-m)*b0 m =
      -(α*(m:ℂ)+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℂ)*b0 l)) :
    (m:ℂ)*((N:ℂ)-m)*(b m-b0 m) =
      -(horizonForcing δ b m+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℂ)*(b l-b0 l)) := by
  calc
    _ = (m:ℂ)*((N:ℂ)-m)*b m-(m:ℂ)*((N:ℂ)-m)*b0 m := by ring
    _ = _ := by
      rw [hr,hr0]
      unfold horizonForcing
      simp_rw [add_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring

/-- Exact finite obstruction-difference identity, with the 2N normalization. -/
theorem horizon_obstruction_difference (N : ℕ) (α : ℂ) (δ b b0 : ℕ → ℂ) :
    horizonObstruction (fun j => α*(j:ℂ)+δ j) b N-
      horizonObstruction (fun j => α*(j:ℂ)) b0 N =
    (horizonForcing δ b N+∑ l ∈ Ico 1 N, α*((N-l:ℕ):ℂ)*(b l-b0 l))/(2*(N:ℂ)) := by
  unfold horizonObstruction horizonForcing
  simp_rw [add_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- Final finite normalized-residue estimate from proved convolution/sum bounds.
The norms and the N^-1/2 rate are conclusions, not input hypotheses. -/
theorem horizon_obstruction_error {N : ℕ} {α E : ℂ} {d : ℕ → ℂ} {K : ℝ}
    (hN : 1 ≤ N) (hK : 0 ≤ K) (hE : ‖E‖ ≤ K*sqrt (N:ℝ))
    (hs : (∑ l ∈ Ico 1 N, ((N:ℝ)-l)*‖d l‖) ≤ 2*K*exp ‖α‖*sqrt (N:ℝ)) :
    ‖(E+∑ l ∈ Ico 1 N, α*((N-l:ℕ):ℂ)*d l)/(2*(N:ℂ))‖ ≤
      K*(‖α‖*exp ‖α‖+1/2)/sqrt (N:ℝ) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hroot : 0 < sqrt (N:ℝ) := sqrt_pos.mpr hN0
  have hsq := sq_sqrt hN0.le
  have hsum : ‖∑ l ∈ Ico 1 N, α*((N-l:ℕ):ℂ)*d l‖ ≤
      ‖α‖*∑ l ∈ Ico 1 N, ((N:ℝ)-l)*‖d l‖ := by
    calc
      _ ≤ ∑ l ∈ Ico 1 N, ‖α*((N-l:ℕ):ℂ)*d l‖ := norm_sum_le _ _
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l hl
        have hlN := (mem_Ico.mp hl).2
        rw [norm_mul,norm_mul,Complex.norm_natCast,Nat.cast_sub hlN.le]
        ring
  rw [norm_div]
  have hden : ‖2*(N:ℂ)‖ = 2*(N:ℝ) := by simp [norm_mul]
  rw [hden]
  calc
    _ ≤ (K*sqrt (N:ℝ)+‖α‖*(2*K*exp ‖α‖*sqrt (N:ℝ)))/(2*(N:ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_add_le _ _).trans (add_le_add hE
        (hsum.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))))
    _ = _ := by
      apply (div_eq_div_iff (by positivity : 2*(N:ℝ) ≠ 0) hroot.ne').mpr
      calc
        _ = K*(1+2*‖α‖*exp ‖α‖)*(sqrt (N:ℝ))^2 := by ring
        _ = _ := by rw [hsq]; ring
/-- Complete generic finite-convolution stability theorem, H8 (20).
Inputs are primitive potential-coefficient errors and the two exact signed
recurrences. The residue error and its N^-1/2 rate are proved here. Physical
Lambert/Cauchy coefficient estimates and model identity are separate gates. -/
theorem horizon_finite_stability {N : ℕ} {α : ℂ} {δ b b0 : ℕ → ℂ} {C : ℝ}
    (hN : 2 ≤ N) (hC : 0 ≤ C)
    (hδ : ∀ j, 1 ≤ j → j ≤ N → ‖δ j‖ ≤ C*sqrt (j:ℝ))
    (hr : ∀ m, 0 < m → m < N → (m:ℂ)*((N:ℂ)-m)*b m =
      -((α*(m:ℂ)+δ m)+∑ l ∈ Ico 1 m, (α*((m-l:ℕ):ℂ)+δ (m-l))*b l))
    (hr0 : ∀ m, 0 < m → m < N → (m:ℂ)*((N:ℂ)-m)*b0 m =
      -(α*(m:ℂ)+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℂ)*b0 l)) :
    ‖horizonObstruction (fun j => α*(j:ℂ)+δ j) b N-
      horizonObstruction (fun j => α*(j:ℂ)) b0 N‖ ≤
      (C*(1+2*((‖α‖+C)*exp (‖α‖+C))))*(‖α‖*exp ‖α‖+1/2)/sqrt (N:ℝ) := by
  let B := ‖α‖+C
  let D := B*exp B
  let K := C*(1+2*D)
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) hC
  have hD : 0 ≤ D := mul_nonneg hB (exp_pos _).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hw (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) : ‖α*(j:ℂ)+δ j‖ ≤ B*(j:ℝ) := by
    have hj : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj1
    have hs : sqrt (j:ℝ) ≤ (j:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    calc
      _ ≤ ‖α*(j:ℂ)‖+‖δ j‖ := norm_add_le _ _
      _ ≤ ‖α‖*(j:ℝ)+C*sqrt (j:ℝ) := by simpa [norm_mul] using add_le_add_left (hδ j hj1 hjN) ‖α*(j:ℂ)‖
      _ ≤ ‖α‖*(j:ℝ)+C*(j:ℝ) := add_le_add_left (mul_le_mul_of_nonneg_left hs hC) _
      _ = _ := by dsimp [B]; ring
  have hb : ∀ m, 0 < m → m < N → ((N:ℝ)-m)*‖b m‖ ≤ D :=
    horizon_envelope_uniform hN hB hw hr
  have hE (m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) : ‖horizonForcing δ b m‖ ≤ K*sqrt (m:ℝ) :=
    horizon_perturbation_convolution hm hmN hC hD hδ hb
  have hdrec (m : ℕ) (hm : 0 < m) (hmN : m < N) :
      (m:ℂ)*((N:ℂ)-m)*(b m-b0 m) =
        -(horizonForcing δ b m+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℂ)*(b l-b0 l)) :=
    horizon_difference_recurrence (hr m hm hmN) (hr0 m hm hmN)
  have hsum := horizon_forced_sum hN (norm_nonneg α) hK rfl
    (fun m hm hmN => hE m hm hmN.le) hdrec
  rw [horizon_obstruction_difference]
  exact horizon_obstruction_error (by omega) hK (hE N (by omega) le_rfl) hsum
end RWZ
