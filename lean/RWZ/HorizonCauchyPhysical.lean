import RWZ.HorizonCauchyCoefficients
import RWZ.LambertGlobalBound

namespace RWZ
open Real Set

/-- Instantiate the angular bridge with the proved actual RW weighted bound. -/
theorem physical_rw_remainder_taylor_sqrt (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ‖horizonTaylorCoefficient (physicalRWRemainder L) n‖ ≤ K*sqrt (n:ℝ) := by
  obtain ⟨M,hM,hb⟩ := physical_rw_global_weighted_bound L
  refine ⟨64*exp 1*M, by positivity, ?_⟩
  intro n hn
  exact horizon_weighted_taylor_bound (physical_rw_remainder_analytic L) hM hb hn

/-- The same argument for the actual polar remainder, with its domain explicit. -/
theorem physical_zerilli_remainder_taylor_sqrt {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ‖horizonTaylorCoefficient (physicalZerilliRemainder lam) n‖ ≤ K*sqrt (n:ℝ) := by
  obtain ⟨M,hM,hb⟩ := physical_zerilli_global_weighted_bound hlam
  refine ⟨64*exp 1*M, by positivity, ?_⟩
  intro n hn
  exact horizon_weighted_taylor_bound (physical_zerilli_remainder_analytic hlam) hM hb hn

/-- Coefficients of the actual RW potential, with the exact +3/4 principal term. -/
theorem physical_rw_taylor_coefficient_sqrt (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ‖horizonTaylorCoefficient (physicalComplexRW L) n-(3/4:ℂ)*(n:ℂ)‖ ≤ K*sqrt (n:ℝ) := by
  obtain ⟨K,hK,hb⟩ := physical_rw_remainder_taylor_sqrt L
  refine ⟨K,hK,?_⟩
  intro n hn
  have hc := horizon_remainder_coefficient
    (physical_complex_rw_analytic L 0 (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))) (3/4) n
  have he : horizonTaylorCoefficient (physicalRWRemainder L) n =
      horizonTaylorCoefficient (physicalComplexRW L) n-(3/4:ℂ)*(n:ℂ) := hc
  rw [←he]
  exact hb n hn

/-- Actual polar coefficients have principal slope -1/4, not +3/4. -/
theorem physical_zerilli_taylor_coefficient_sqrt {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ‖horizonTaylorCoefficient (physicalComplexZerilli lam) n-(-1/4:ℂ)*(n:ℂ)‖ ≤ K*sqrt (n:ℝ) := by
  obtain ⟨K,hK,hb⟩ := physical_zerilli_remainder_taylor_sqrt hlam
  refine ⟨K,hK,?_⟩
  intro n hn
  have hc := horizon_remainder_coefficient
    (physical_complex_zerilli_analytic hlam 0 (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))) (-1/4) n
  have he : horizonTaylorCoefficient (physicalZerilliRemainder lam) n =
      horizonTaylorCoefficient (physicalComplexZerilli lam) n-(-1/4:ℂ)*(n:ℂ) := hc
  rw [←he]
  exact hb n hn

end RWZ
