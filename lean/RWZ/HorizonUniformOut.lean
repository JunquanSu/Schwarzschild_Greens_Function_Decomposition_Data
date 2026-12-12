import RWZ.Algebra

namespace RWZ
open Real Complex Set Filter Finset
open scoped Topology

theorem horizon_out_double_distance (s : ℂ) (m : ℕ) :
    ‖(m:ℂ)-2*s‖ = 2*‖s-(m:ℂ)/2‖ := by
  rw [show (m:ℂ)-2*s = (-2)*(s-(m:ℂ)/2) by ring,norm_mul]
  norm_num

/-- Uniform frequency denominator estimate from primitive geometric lattice
separation. The lower estimate also explicitly excludes field-zero poles. -/
theorem horizon_out_denominator_lower {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ m : ℕ, 0 < m → δ ≤ ‖s-(m:ℂ)/2‖)
    (m : ℕ) (hm : 0 < m) :
    ‖s‖ ≤ max 1 (1/(2*δ))*‖(m:ℂ)*((m:ℂ)-2*s)‖ := by
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hdiff : 2*δ ≤ ‖(m:ℂ)-2*s‖ := by
    rw [horizon_out_double_distance]
    exact mul_le_mul_of_nonneg_left (hsep m hm) (by norm_num)
  have hC : 1 ≤ max 1 (1/(2*δ)) := le_max_left _ _
  have hCδ : 1 ≤ max 1 (1/(2*δ))*(2*δ) :=
    (div_le_iff₀ (by positivity : 0 < 2*δ)).mp (le_max_right _ _)
  rw [norm_mul,Complex.norm_natCast]
  by_cases hms : (m:ℝ) < ‖s‖
  · have ht := norm_sub_norm_le (2*s) (m:ℂ)
    rw [norm_sub_rev] at ht
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_natCast] at ht
    have hd : ‖s‖ ≤ ‖(m:ℂ)-2*s‖ := by linarith
    calc
      _ ≤ ‖(m:ℂ)-2*s‖ := hd
      _ ≤ (m:ℝ)*‖(m:ℂ)-2*s‖ := le_mul_of_one_le_left (norm_nonneg _) hm1
      _ ≤ _ := le_mul_of_one_le_left
        (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg ((m:ℂ)-2*s))) hC
  · have hsm : ‖s‖ ≤ (m:ℝ) := le_of_not_gt hms
    have hh := mul_le_mul_of_nonneg_left hdiff
      (show 0 ≤ max 1 (1/(2*δ))*(m:ℝ) by positivity)
    have hg := mul_le_mul_of_nonneg_left hCδ (Nat.cast_nonneg m)
    nlinarith

theorem horizon_out_denominator_inverse {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : s ≠ 0)
    (hsep : ∀ m : ℕ, 0 < m → δ ≤ ‖s-(m:ℂ)/2‖)
    (m : ℕ) (hm : 0 < m) :
    ‖((m:ℂ)*((m:ℂ)-2*s))⁻¹‖ ≤ max 1 (1/(2*δ))/‖s‖ := by
  have hl := horizon_out_denominator_lower hδ hsep m hm
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hd : 0 < ‖(m:ℂ)*((m:ℂ)-2*s)‖ := by
    by_contra hn
    have he := le_antisymm (le_of_not_gt hn) (norm_nonneg ((m:ℂ)*((m:ℂ)-2*s)))
    rw [he,mul_zero] at hl
    linarith
  rw [norm_inv,inv_eq_one_div]
  exact (div_le_div_iff₀ hd hsn).mpr (by simpa using hl)

/-- The same explicit circles used by the source avoid EVERY OUT lattice
point, uniformly in angle and in both frequency half-planes. -/
theorem horizon_out_circle_separation {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (m : ℕ) :
    (1/8:ℝ) ≤ ‖s-(m:ℂ)/2‖ := by
  by_cases hnm : n < m
  · have hnmr : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hnm
    have hh := norm_sub_norm_le ((m:ℂ)/2) s
    rw [norm_sub_rev] at hh
    simp only [norm_div,Complex.norm_natCast,Complex.norm_ofNat,hs] at hh
    linarith
  · have hmn : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_of_not_gt hnm)
    have hh := norm_sub_norm_le s ((m:ℂ)/2)
    simp only [norm_div,Complex.norm_natCast,Complex.norm_ofNat,hs] at hh
    linarith

theorem horizon_out_circle_denominator_inverse {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (m : ℕ) (hm : 0 < m) :
    ‖((m:ℂ)*((m:ℂ)-2*s))⁻¹‖ ≤ 4/‖s‖ := by
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by rw [hs]; positivity)
  have hh := horizon_out_denominator_inverse (by norm_num : (0:ℝ) < 1/8) hs0
    (fun j _ => horizon_out_circle_separation n hs j) m hm
  norm_num at hh ⊢
  exact hh

theorem horizon_out_circle_nonresonant {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (m : ℕ) : (m:ℂ)-2*s ≠ 0 := by
  apply norm_pos_iff.mp
  rw [horizon_out_double_distance]
  have hh := horizon_out_circle_separation n hs m
  linarith

theorem horizon_out_circle_simple_inverse {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (m : ℕ) :
    ‖((m:ℂ)-2*s)⁻¹‖ ≤ 4 := by
  have hp : 0 < ‖(m:ℂ)-2*s‖ := norm_pos_iff.mpr (horizon_out_circle_nonresonant n hs m)
  rw [norm_inv,inv_eq_one_div]
  apply (div_le_iff₀ hp).mpr
  rw [horizon_out_double_distance]
  have hh := horizon_out_circle_separation n hs m
  linarith

end RWZ
