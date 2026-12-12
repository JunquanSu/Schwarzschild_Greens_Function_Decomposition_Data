import RWZ.HorizonArcGeometry
import RWZ.PhysicalFrobeniusODE
import Mathlib.Analysis.SpecificLimits.Normed

namespace RWZ
open Finset Real

theorem horizon_arc_choose_raise (m p : ℕ) :
    ((m:ℝ)+1)*((m+p).choose p:ℝ) ≤
      ((p:ℝ)+1)*((m+(p+1)).choose (p+1):ℝ) := by
  have hn := Nat.succ_mul_choose_eq (m+p) p
  have h : ((m:ℝ)+(p:ℝ)+1)*((m+p).choose p:ℝ) =
      ((m+(p+1)).choose (p+1):ℝ)*((p:ℝ)+1) := by
    exact_mod_cast hn
  nlinarith [mul_nonneg (show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p)
    (show (0:ℝ) ≤ ((m+p).choose p:ℝ) from Nat.cast_nonneg _)]

/-- The exact binomial generating sum, with nonnegative radius and strict
unit-disk domain explicit. -/
theorem horizon_arc_binomial_sum (p : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ => ((m+p).choose p:ℝ)*q^m) (1/(1-q)^(p+1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg hq0])

/-- Uniform sum bound for the actual constructed envelope on any separated
parameter, before specializing to actual physical Taylor coefficients. -/
theorem horizon_arc_envelope_bound (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hclear : ∀ m : ℕ, 0 < m → (1/4:ℝ) ≤ ‖(m:ℂ)+2*s‖)
    (p : ℕ) (hp : C ≤ (1/4:ℝ)*((p:ℝ)+1)) {z : ℂ} (hz : R*‖z‖ < 1) :
    ‖physicalFrobeniusEulerSum w s 0 z‖ ≤ 1/(1-R*‖z‖)^(p+1) := by
  have hb := horizon_arc_coefficient_majorant w s hC hR (by norm_num) hw hclear p hp
  unfold physicalFrobeniusEulerSum
  apply tsum_of_norm_bounded (horizon_arc_binomial_sum p (by positivity) hz)
  intro m
  simp only [pow_zero,one_mul,norm_mul,norm_pow]
  calc
    _ ≤ (R^m*((m+p).choose p:ℝ))*‖z‖^m :=
      mul_le_mul_of_nonneg_right (hb m) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- First weighted generating sum dominates the extra index from the
frequency estimate. All constants are printed rather than fitted. -/
theorem horizon_arc_envelope_frequency (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hclear : ∀ m : ℕ, 0 < m → (1/4:ℝ) ≤ ‖(m:ℂ)+2*s‖)
    (p : ℕ) (hp : C ≤ (1/4:ℝ)*((p:ℝ)+1)) {z : ℂ} (hz : R*‖z‖ < 1) :
    ‖s‖*‖physicalFrobeniusEulerSum w s 0 z-1‖ ≤
      ((p:ℝ)+1)/(1-R*‖z‖)^(p+2) := by
  have hs := Summable.of_norm (physical_frobenius_local_summable w s hC hR hw hz)
  have hh := (hs.hasSum.sub (hasSum_ite_eq (0:ℕ) (1:ℂ))).mul_left s
  have he : HasSum (fun m : ℕ => s*(physicalFrobeniusCoeff w s m*z^m-
      (if m=0 then 1 else 0))) (s*(physicalFrobeniusEulerSum w s 0 z-1)) := by
    simpa only [physicalFrobeniusEulerSum,pow_zero,one_mul] using hh
  have hg := (horizon_arc_binomial_sum (p+1) (by positivity) hz).mul_left ((p:ℝ)+1)
  have hbound (m : ℕ) : ‖s*(physicalFrobeniusCoeff w s m*z^m-(if m=0 then 1 else 0))‖ ≤
      ((p:ℝ)+1)*(((m+(p+1)).choose (p+1):ℝ)*(R*‖z‖)^m) := by
    by_cases hm : m=0
    · subst m; simp [physical_frobenius_unit]; positivity
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      simp only [hm,if_false,sub_zero,norm_mul,norm_pow]
      calc
        _ = (‖s‖*‖physicalFrobeniusCoeff w s m‖)*‖z‖^m := by ring
        _ ≤ (((m:ℝ)+1)*R^m*((m+p).choose p:ℝ))*‖z‖^m :=
          mul_le_mul_of_nonneg_right (horizon_arc_coefficient_frequency w s hC.le hR hw hclear p hp m hm0) (by positivity)
        _ = (((m:ℝ)+1)*((m+p).choose p:ℝ))*(R*‖z‖)^m := by rw [mul_pow]; ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right (horizon_arc_choose_raise m p)
            (show 0 ≤ (R*‖z‖)^m by positivity) using 1 <;> ring
  have hb := he.norm_le_of_bounded hg hbound
  simpa only [norm_mul,show p+1+1=p+2 by omega,mul_one_div] using hb

theorem horizon_arc_choose_raise_twice (m p : ℕ) :
    (m:ℝ)*((m:ℝ)+1)*((m+p).choose p:ℝ) ≤
      ((p:ℝ)+1)*((p:ℝ)+2)*((m+(p+2)).choose (p+2):ℝ) := by
  calc
    _ ≤ ((m:ℝ)+1)*(((m:ℝ)+1)*((m+p).choose p:ℝ)) := by
      have hh : (m:ℝ) ≤ (m:ℝ)+1 := by linarith
      convert mul_le_mul_of_nonneg_right hh
        (show 0 ≤ ((m:ℝ)+1)*((m+p).choose p:ℝ) by positivity) using 1 <;> ring
    _ ≤ ((m:ℝ)+1)*(((p:ℝ)+1)*((m+(p+1)).choose (p+1):ℝ)) :=
      mul_le_mul_of_nonneg_left (horizon_arc_choose_raise m p) (by positivity)
    _ = ((p:ℝ)+1)*(((m:ℝ)+1)*((m+(p+1)).choose (p+1):ℝ)) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (horizon_arc_choose_raise m (p+1))
        (show 0 ≤ (p:ℝ)+1 by positivity)
      simpa only [Nat.cast_add,Nat.cast_one,show p+1+1=p+2 by omega,
        show (p:ℝ)+1+1=(p:ℝ)+2 by ring,mul_assoc] using hh

/-- The actual Euler derivative has the same inverse-frequency gain.
Together with the previous lemma this controls both state rows. -/
theorem horizon_arc_euler_frequency (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hclear : ∀ m : ℕ, 0 < m → (1/4:ℝ) ≤ ‖(m:ℂ)+2*s‖)
    (p : ℕ) (hp : C ≤ (1/4:ℝ)*((p:ℝ)+1)) {z : ℂ} (hz : R*‖z‖ < 1) :
    ‖s‖*‖physicalFrobeniusEulerSum w s 1 z‖ ≤
      (((p:ℝ)+1)*((p:ℝ)+2))/(1-R*‖z‖)^(p+3) := by
  have hg := (horizon_arc_binomial_sum (p+2) (by positivity) hz).mul_left (((p:ℝ)+1)*((p:ℝ)+2))
  have he : ‖s‖*‖physicalFrobeniusEulerSum w s 1 z‖ =
      ‖∑' m : ℕ, s*((m:ℂ)*physicalFrobeniusCoeff w s m*z^m)‖ := by
    rw [tsum_mul_left,norm_mul]
    simp only [physicalFrobeniusEulerSum,pow_one]
  rw [he]
  apply (tsum_of_norm_bounded hg _).trans_eq
  · simp only [show p+2+1=p+3 by omega,mul_one_div]
  · intro m
    by_cases hm : m=0
    · subst m; simp; positivity
    · simp only [norm_mul,Complex.norm_natCast,norm_pow]
      calc
        _ = ((m:ℝ)*(‖s‖*‖physicalFrobeniusCoeff w s m‖))*‖z‖^m := by ring
        _ ≤ ((m:ℝ)*(((m:ℝ)+1)*R^m*((m+p).choose p:ℝ)))*‖z‖^m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (horizon_arc_coefficient_frequency w s hC hR hw hclear p hp m (Nat.pos_of_ne_zero hm))
            (Nat.cast_nonneg m)) (by positivity)
        _ = ((m:ℝ)*((m:ℝ)+1)*((m+p).choose p:ℝ))*(R*‖z‖)^m := by rw [mul_pow]; ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_right (horizon_arc_choose_raise_twice m p)
            (show 0 ≤ (R*‖z‖)^m by positivity) using 1 <;> ring

end RWZ
