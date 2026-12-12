import RWZ.HorizonModelObstruction

namespace RWZ
open Real Finset

noncomputable def horizonStabilityConstant (α : ℂ) (C : ℝ) : ℝ :=
  C*(1+2*((‖α‖+C)*exp (‖α‖+C)))*(‖α‖*exp ‖α‖+1/2)

/-- The comparison recurrence is no longer an input: its exact solution and
obstruction have been constructed. Physical coefficient/source identification
is still required to instantiate the remaining raw recurrence and delta bound. -/
theorem horizon_product_stability {n : ℕ} {β C : ℝ} {δ b : ℕ → ℂ}
    (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hδ : ∀ j, 1 ≤ j → j ≤ n+1 → ‖δ j‖ ≤ C*sqrt (j:ℝ))
    (hr : ∀ m, 0 < m → m < n+1 → (m:ℂ)*(((n+1:ℕ):ℂ)-m)*b m =
      -((((β*(β-1):ℝ):ℂ)*(m:ℂ)+δ m)+∑ l ∈ Ico 1 m,
        (((β*(β-1):ℝ):ℂ)*((m-l:ℕ):ℂ)+δ (m-l))*b l)) :
    ‖horizonObstruction (fun j => ((β*(β-1):ℝ):ℂ)*(j:ℂ)+δ j) b (n+1)-
      (modelProductResidue β (n+1):ℂ)‖ ≤
      horizonStabilityConstant ((β*(β-1):ℝ):ℂ) C/sqrt ((n+1:ℕ):ℝ) := by
  have h := horizon_finite_stability (N := n+1) (α := ((β*(β-1):ℝ):ℂ))
    (b0 := modelExactSequence (n+1) β) (by omega) hC hδ hr
    (fun m hm hmN => model_exact_recurrence (n+1) β m hm hmN)
  rw [model_exact_obstruction] at h
  exact h

/-- Complete finite RW coefficient remainder from primitive coefficient
control and the exact source recurrence. The physical Lambert bound is OPEN. -/
theorem horizon_rw_coefficient_remainder {n : ℕ} {C : ℝ} {δ b : ℕ → ℂ}
    (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hδ : ∀ j, 1 ≤ j → j ≤ n+1 → ‖δ j‖ ≤ C*sqrt (j:ℝ))
    (hr : ∀ m, 0 < m → m < n+1 → (m:ℂ)*(((n+1:ℕ):ℂ)-m)*b m =
      -(((3/4:ℂ)*(m:ℂ)+δ m)+∑ l ∈ Ico 1 m,
        ((3/4:ℂ)*((m-l:ℕ):ℂ)+δ (m-l))*b l)) :
    ‖horizonObstruction (fun j => (3/4:ℂ)*(j:ℂ)+δ j) b (n+1)-(1/(2*π):ℂ)‖ ≤
      horizonStabilityConstant (3/4) C/sqrt ((n+1:ℕ):ℝ)+1/(π*(2*(n:ℝ)+1)) := by
  have hs := horizon_product_stability (β := -1/2) (b := b) hn hC hδ
  rw [model_product_rw] at hs
  have ha : (((-1/2:ℝ)*((-1/2:ℝ)-1):ℝ):ℂ) = (3/4:ℂ) := by norm_num
  rw [ha] at hs
  have hh := hs hr
  have hm : ‖(horizonModelRW (n+1):ℂ)-(1/(2*π):ℂ)‖ ≤ 1/(π*(2*(n:ℝ)+1)) := by
    have he : (horizonModelRW (n+1):ℂ)-(1/(2*π):ℂ) =
        ((horizonModelRW (n+1)-1/(2*π):ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact horizon_model_rw_error n
  calc
    _ = ‖(horizonObstruction (fun j => (3/4:ℂ)*(j:ℂ)+δ j) b (n+1)-(horizonModelRW (n+1):ℂ))+
      ((horizonModelRW (n+1):ℂ)-(1/(2*π):ℂ))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hh hm)

theorem horizon_z_coefficient_remainder {n : ℕ} {C : ℝ} {δ b : ℕ → ℂ}
    (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hδ : ∀ j, 1 ≤ j → j ≤ n+1 → ‖δ j‖ ≤ C*sqrt (j:ℝ))
    (hr : ∀ m, 0 < m → m < n+1 → (m:ℂ)*(((n+1:ℕ):ℂ)-m)*b m =
      -(((-1/4:ℂ)*(m:ℂ)+δ m)+∑ l ∈ Ico 1 m,
        ((-1/4:ℂ)*((m-l:ℕ):ℂ)+δ (m-l))*b l)) :
    ‖horizonObstruction (fun j => (-1/4:ℂ)*(j:ℂ)+δ j) b (n+1)+(1/(2*π):ℂ)‖ ≤
      horizonStabilityConstant (-1/4) C/sqrt ((n+1:ℕ):ℝ)+1/(2*π*(2*((n+1:ℕ):ℝ)+1)) := by
  have hs := horizon_product_stability (β := 1/2) (b := b) hn hC hδ
  rw [model_product_z] at hs
  have ha : (((1/2:ℝ)*((1/2:ℝ)-1):ℝ):ℂ) = (-1/4:ℂ) := by norm_num
  rw [ha] at hs
  have hh := hs hr
  have hm : ‖(horizonModelZ (n+1):ℂ)+(1/(2*π):ℂ)‖ ≤ 1/(2*π*(2*((n+1:ℕ):ℝ)+1)) := by
    have he : (horizonModelZ (n+1):ℂ)+(1/(2*π):ℂ) =
        ((horizonModelZ (n+1)+1/(2*π):ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact horizon_model_z_error (n+1) (by omega)
  calc
    _ = ‖(horizonObstruction (fun j => (-1/4:ℂ)*(j:ℂ)+δ j) b (n+1)-(horizonModelZ (n+1):ℂ))+
      ((horizonModelZ (n+1):ℂ)+(1/(2*π):ℂ))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hh hm)
end RWZ
