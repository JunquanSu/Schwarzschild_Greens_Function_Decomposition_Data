import RWZ.PhysicalHorizonDisk

namespace RWZ
open Real Complex Filter
open scoped Topology

/-- A known exact input checks the recursively constructed family, including
the values assigned by field division at resonance. -/
theorem physical_frobenius_zero_potential_coeff (s : ℂ) (m : ℕ) :
    physicalFrobeniusCoeff (fun _ => 0) s m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [physical_frobenius_unit]
  | succ n => simp [physical_frobenius_step]

theorem physical_frobenius_zero_potential_horizon (s X : ℂ) :
    physicalFrobeniusHorizon (fun _ => 0) s X = Complex.exp (s*X) := by
  have he (z : ℂ) : physicalFrobeniusEulerSum (fun _ => 0) s 0 z = 1 := by
    unfold physicalFrobeniusEulerSum
    rw [tsum_eq_single 0]
    · simp [physical_frobenius_zero_potential_coeff]
    · intro m hm
      simp [physical_frobenius_zero_potential_coeff,hm]
  simp [physicalFrobeniusHorizon,he]

private theorem linear_coeff_not_summable (w : ℕ → ℂ) (α : ℂ)
    (hα : (1/4:ℝ) ≤ ‖α‖) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ n : ℕ, 1 ≤ n → ‖w n-α*(n:ℂ)‖ ≤ C*sqrt (n:ℝ)) : ¬Summable w := by
  intro hs
  have he : ∀ᶠ n in atTop, ‖w n‖ < 1 :=
    hs.tendsto_atTop_zero.norm.eventually (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < (1:ℝ)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N:ℝ) (4*(C+1)))
  have hmN : (N:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmC : 4*(C+1) < (m:ℝ) := (le_max_right _ _).trans_lt hm
  have hm1 : 1 < (m:ℝ) := by linarith
  have hNm : N < m := by exact_mod_cast hmN
  have hmp : 1 ≤ m := by exact_mod_cast hm1.le
  have hNm2 : N ≤ m^2 := by nlinarith
  have hm2 : 1 ≤ m^2 := by nlinarith
  have hsmall := hN (m^2) hNm2
  have hb := hw (m^2) hm2
  have hsqrt : sqrt ((m^2:ℕ):ℝ) = (m:ℝ) := by
    rw [Nat.cast_pow,sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg m)]
  rw [hsqrt] at hb
  have ht : ‖α‖*(m:ℝ)^2 ≤ ‖w (m^2)‖+‖w (m^2)-α*((m^2:ℕ):ℂ)‖ := by
    calc
      _ = ‖α*((m^2:ℕ):ℂ)‖ := by simp [norm_mul,Complex.norm_natCast]
      _ = ‖w (m^2)-(w (m^2)-α*((m^2:ℕ):ℂ))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hl := mul_le_mul_of_nonneg_right hα (sq_nonneg (m:ℝ))
  have hp : 0 < (m:ℝ)*((m:ℝ)-4*(C+1)) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The physical Taylor series cannot be extended to z=1 by declaring
ordinary coefficient summability: its actual coefficients do not even
tend to zero. This is a negative control of the open-disk boundary. -/
theorem physical_rw_coefficients_not_summable (L : ℝ) :
    ¬Summable (physicalRWCoeff L) := by
  obtain ⟨C,hC,hb⟩ := physical_rw_taylor_coefficient_sqrt L
  apply linear_coeff_not_summable (physicalRWCoeff L) (3/4) (by norm_num) hC
  intro n hn
  simpa only [physicalRWCoeff,physical_taylor_normalizations] using hb n hn

theorem physical_zerilli_coefficients_not_summable {lam : ℝ} (hlam : 0 < lam) :
    ¬Summable (physicalZerilliCoeff lam) := by
  obtain ⟨C,hC,hb⟩ := physical_zerilli_taylor_coefficient_sqrt hlam
  apply linear_coeff_not_summable (physicalZerilliCoeff lam) (-1/4) (by norm_num) hC
  intro n hn
  simpa only [physicalZerilliCoeff,physical_taylor_normalizations] using hb n hn

end RWZ
