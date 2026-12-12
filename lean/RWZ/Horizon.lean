import RWZ.Algebra

namespace RWZ
open Complex

/-- Exact Frobenius divisor geometry. Clearance is explicit and quantified
at this n; an eventual full lattice clearance theorem remains separate. -/
theorem horizon_divisor_lower (n : ℝ) (k : ℂ) (δ : ℝ)
    (hn : 1 ≤ n) (hδ : 0 < δ)
    (hclear : δ ≤ ‖k+Complex.I*(n/2)‖) :
    min 1 (2*δ) * ‖k‖ ≤ n*‖(n:ℂ)-2*Complex.I*k‖ := by
  have hn0 : 0 ≤ n := by linarith
  have hnNorm : ‖(n:ℂ)‖ = n := by simp [abs_of_nonneg hn0]
  have htwo : ‖(2:ℂ)*Complex.I*k‖ = 2*‖k‖ := by
    simp [norm_mul]
  have heq : (n:ℂ)-2*Complex.I*k =
      (-2*Complex.I)*(k+Complex.I*(n/2)) := by
    calc
      _ = -2*Complex.I*k + (n:ℂ) := by ring
      _ = _ := by ring_nf; simp [Complex.I_sq]
  have hnorm : ‖(n:ℂ)-2*Complex.I*k‖ = 2*‖k+Complex.I*(n/2)‖ := by
    rw [heq, norm_mul]
    norm_num [norm_mul]
  have hclear' : 2*δ ≤ ‖(n:ℂ)-2*Complex.I*k‖ := by rw [hnorm]; linarith
  have ht : 2*‖k‖ ≤ n+‖(n:ℂ)-2*Complex.I*k‖ := by
    have ht := norm_sub_le (n:ℂ) ((n:ℂ)-2*Complex.I*k)
    simp only [sub_sub_cancel, htwo, hnNorm] at ht
    exact ht
  have hnorm0 : 0 ≤ ‖(n:ℂ)-2*Complex.I*k‖ := norm_nonneg _
  by_cases hnk : n ≤ ‖k‖
  · have hmin := min_le_left (1:ℝ) (2*δ)
    nlinarith
  · have hmin := min_le_right (1:ℝ) (2*δ)
    have hk : 0 ≤ ‖k‖ := norm_nonneg _
    nlinarith
end RWZ
