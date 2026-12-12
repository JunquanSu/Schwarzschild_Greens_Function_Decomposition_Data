import RWZ.PhysicalFrobeniusConvergence
import Mathlib.Data.Nat.Choose.Sum

namespace RWZ
open Finset

/-- The exact empty-prefix convention and hockey-stick identity. -/
theorem horizon_arc_choose_prefix (m p : ℕ) :
    ∑ l ∈ range m, (l+p).choose p = (m+p).choose (p+1) := by
  cases m with
  | zero => simp
  | succ n => simpa only [Nat.succ_eq_add_one,Nat.add_right_comm] using Nat.sum_range_add_choose n p

/-- The cancellation that makes the recurrence majorant independent of m. -/
theorem horizon_arc_choose_balance (m p : ℕ) :
    ((m+p).choose (p+1):ℝ)*((p:ℝ)+1) = (m:ℝ)*((m+p).choose p:ℝ) := by
  have h := Nat.choose_succ_right_eq (m+p) p
  have he : m+p-p = m := by omega
  rw [he] at h
  exact_mod_cast h.trans (Nat.mul_comm _ _)

theorem horizon_arc_choose_prefix_real (m p : ℕ) :
    (∑ l ∈ range m, ((l+p).choose p:ℝ))*((p:ℝ)+1) =
      (m:ℝ)*((m+p).choose p:ℝ) := by
  rw [← Nat.cast_sum,horizon_arc_choose_prefix]
  exact horizon_arc_choose_balance m p

theorem horizon_arc_numerator_range (w : ℕ → ℂ) (s : ℂ) {m : ℕ} (hm : 0 < m) :
    w m+∑ l ∈ Ico 1 m, w (m-l)*physicalFrobeniusCoeff w s l =
      ∑ l ∈ range m, w (m-l)*physicalFrobeniusCoeff w s l := by
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
  simp [physical_frobenius_unit]

/-- Uniform majorant for the ACTUAL recursively constructed coefficients.
Only primitive potential coefficients and denominator clearance are inputs. -/
theorem horizon_arc_coefficient_majorant (w : ℕ → ℂ) (s : ℂ)
    {C R d : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hd : 0 < d)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hclear : ∀ m : ℕ, 0 < m → d ≤ ‖(m:ℂ)+2*s‖)
    (p : ℕ) (hp : C ≤ d*((p:ℝ)+1)) :
    ∀ m : ℕ, ‖physicalFrobeniusCoeff w s m‖ ≤ R^m*((m+p).choose p:ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [physical_frobenius_unit]
    | succ n =>
      let m := n+1
      have hm : 0 < m := by dsimp [m]; omega
      have hden : 0 < ‖(m:ℂ)*((m:ℂ)+2*s)‖ := by
        rw [norm_mul,Complex.norm_natCast]
        exact mul_pos (Nat.cast_pos.mpr hm) (lt_of_lt_of_le hd (hclear m hm))
      have hnum : ‖∑ l ∈ range m, w (m-l)*physicalFrobeniusCoeff w s l‖ ≤
          C*R^m*(∑ l ∈ range m, ((l+p).choose p:ℝ)) := by
        calc
          _ ≤ ∑ l ∈ range m, ‖w (m-l)*physicalFrobeniusCoeff w s l‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ range m, C*R^m*((l+p).choose p:ℝ) := by
            apply sum_le_sum
            intro l hl
            rw [norm_mul]
            calc
              _ ≤ (C*R^(m-l))*(R^l*((l+p).choose p:ℝ)) :=
                mul_le_mul (hw (m-l)) (ih l (mem_range.mp hl)) (norm_nonneg _) (by positivity)
              _ = (C*((l+p).choose p:ℝ))*(R^(m-l)*R^l) := by ring
              _ = _ := by rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hl).le]; ring
          _ = _ := by rw [mul_sum]
      rw [physical_frobenius_step,horizon_arc_numerator_range w s (by omega),norm_div]
      change _ ≤ R^m*((m+p).choose p:ℝ)
      apply (div_le_iff₀ hden).mpr
      calc
        _ ≤ C*R^m*(∑ l ∈ range m, ((l+p).choose p:ℝ)) := hnum
        _ ≤ (d*((p:ℝ)+1))*R^m*(∑ l ∈ range m, ((l+p).choose p:ℝ)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
            (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
        _ = (R^m*((m+p).choose p:ℝ))*((m:ℝ)*d) := by
          have hbal := horizon_arc_choose_prefix_real m p
          calc
            _ = (R^m*d)*((∑ l ∈ range m, ((l+p).choose p:ℝ))*((p:ℝ)+1)) := by ring
            _ = (R^m*d)*((m:ℝ)*((m+p).choose p:ℝ)) := by rw [hbal]
            _ = _ := by ring
        _ ≤ _ := by
          rw [norm_mul,Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hclear m hm) (Nat.cast_nonneg m))
            (by positivity)

/-- A second pass through the actual recurrence retains the denominator.
This is what supplies a frequency gain without an index-dependent cutoff. -/
theorem horizon_arc_coefficient_denominator (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hclear : ∀ m : ℕ, 0 < m → (1/4:ℝ) ≤ ‖(m:ℂ)+2*s‖)
    (p : ℕ) (hp : C ≤ (1/4:ℝ)*((p:ℝ)+1)) (m : ℕ) (hm : 0 < m) :
    ‖(m:ℂ)+2*s‖*‖physicalFrobeniusCoeff w s m‖ ≤ (1/4:ℝ)*R^m*((m+p).choose p:ℝ) := by
  have hb := horizon_arc_coefficient_majorant w s hC hR (by norm_num) hw hclear p hp
  have hs : (m:ℂ)+2*s ≠ 0 := by
    intro he; have hh := hclear m hm; rw [he,norm_zero] at hh; norm_num at hh
  have hr := physical_frobenius_recurrence w s hm hs
  rw [horizon_arc_numerator_range w s hm] at hr
  have hnorm := congrArg norm hr
  simp only [norm_mul,Complex.norm_natCast] at hnorm
  have hnum : ‖∑ l ∈ range m, w (m-l)*physicalFrobeniusCoeff w s l‖ ≤
      C*R^m*(∑ l ∈ range m, ((l+p).choose p:ℝ)) := by
    calc
      _ ≤ ∑ l ∈ range m, ‖w (m-l)*physicalFrobeniusCoeff w s l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ range m, C*R^m*((l+p).choose p:ℝ) := by
        apply sum_le_sum
        intro l hl
        rw [norm_mul]
        calc
          _ ≤ (C*R^(m-l))*(R^l*((l+p).choose p:ℝ)) :=
            mul_le_mul (hw (m-l)) (hb l) (norm_nonneg _) (by positivity)
          _ = (C*((l+p).choose p:ℝ))*(R^(m-l)*R^l) := by ring
          _ = _ := by rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hl).le]; ring
      _ = _ := by rw [mul_sum]
  rw [← hnorm] at hnum
  have hmul := mul_le_mul_of_nonneg_left hnum (show 0 ≤ (p:ℝ)+1 by positivity)
  have hbal := horizon_arc_choose_prefix_real m p
  have he : ((p:ℝ)+1)*(C*R^m*(∑ l ∈ range m, ((l+p).choose p:ℝ))) =
      (m:ℝ)*(C*R^m*((m+p).choose p:ℝ)) := by
    calc
      _ = C*R^m*((∑ l ∈ range m, ((l+p).choose p:ℝ))*((p:ℝ)+1)) := by ring
      _ = _ := by rw [hbal]; ring
  rw [he] at hmul
  have hcan : ((p:ℝ)+1)*(‖(m:ℂ)+2*s‖*‖physicalFrobeniusCoeff w s m‖) ≤
      C*R^m*((m+p).choose p:ℝ) := by
    apply (mul_le_mul_left (show (0:ℝ) < (m:ℝ) by exact_mod_cast hm)).mp
    convert hmul using 1 <;> ring
  have hh := hcan.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
    (Nat.cast_nonneg ((m+p).choose p)))
  apply (mul_le_mul_left (show (0:ℝ) < (p:ℝ)+1 by positivity)).mp
  convert hh using 1 <;> ring

/-- An all-index weighted frequency gain. Clearance converts the triangle
inequality into |s|/(|m+2s|)<=2m+1, and the recurrence cancels the rest. -/
theorem horizon_arc_coefficient_frequency (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hclear : ∀ m : ℕ, 0 < m → (1/4:ℝ) ≤ ‖(m:ℂ)+2*s‖)
    (p : ℕ) (hp : C ≤ (1/4:ℝ)*((p:ℝ)+1)) (m : ℕ) (hm : 0 < m) :
    ‖s‖*‖physicalFrobeniusCoeff w s m‖ ≤ ((m:ℝ)+1)*R^m*((m+p).choose p:ℝ) := by
  have hd := horizon_arc_coefficient_denominator w s hC hR hw hclear p hp m hm
  have ht := norm_sub_le ((m:ℂ)+2*s) (m:ℂ)
  rw [show (m:ℂ)+2*s-(m:ℂ) = 2*s by ring,norm_mul,Complex.norm_natCast] at ht
  norm_num only [Complex.norm_ofNat] at ht
  have hmult := mul_le_mul_of_nonneg_left (hclear m hm) (Nat.cast_nonneg m)
  have hfreq : ‖s‖ ≤ (2*(m:ℝ)+1)*‖(m:ℂ)+2*s‖ := by nlinarith [hclear m hm]
  calc
    _ ≤ ((2*(m:ℝ)+1)*‖(m:ℂ)+2*s‖)*‖physicalFrobeniusCoeff w s m‖ :=
      mul_le_mul_of_nonneg_right hfreq (norm_nonneg _)
    _ = (2*(m:ℝ)+1)*(‖(m:ℂ)+2*s‖*‖physicalFrobeniusCoeff w s m‖) := by ring
    _ ≤ (2*(m:ℝ)+1)*((1/4:ℝ)*R^m*((m+p).choose p:ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := by
      have hfac : (2*(m:ℝ)+1)*(1/4:ℝ) ≤ (m:ℝ)+1 := by nlinarith [show (0:ℝ) ≤ (m:ℝ) from Nat.cast_nonneg m]
      convert mul_le_mul_of_nonneg_right hfac (show 0 ≤ R^m*((m+p).choose p:ℝ) by positivity) using 1 <;> ring

end RWZ
