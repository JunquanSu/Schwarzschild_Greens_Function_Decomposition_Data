import RWZ.SpecialFrequencyCHExactSource

namespace RWZ
open Polynomial
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Exact exp(n)-scaled inputs; their identification with actual source
coefficients is proved below, never assumed. -/
def chExactRWValue : ℕ → ℚ
  | 0 => 0
  | 1 => -3
  | 2 => -9
  | 3 => -45/2
  | 4 => -50
  | 5 => -765/8
  | 6 => -657/5
  | 7 => 7469/240
  | 8 => 8564/7
  | _ => 0

def chExactSeedValue : ℕ → ℚ
  | 0 => 1
  | 1 => 3/7
  | 2 => 6/7
  | 3 => 27/14
  | 4 => 32/7
  | 5 => 625/56
  | 6 => 972/35
  | 7 => 16807/240
  | 8 => 131072/735
  | _ => 0

theorem ch_exact_rw_evaluated (n : ℕ) (hn : n ≤ 8) :
    (chExactPoly chExactRWPoly n).eval 1/(n.factorial:ℚ) = chExactRWValue n := by
  interval_cases n <;>
    norm_num [chExactPoly,chExactStep,chExactRWPoly,chExactRWValue,Nat.factorial,
      derivative_add,derivative_sub,derivative_mul,derivative_X_pow]

theorem ch_exact_seed_evaluated (n : ℕ) (hn : n ≤ 8) :
    (chExactPoly chExactSeedPoly n).eval 1/(n.factorial:ℚ) = chExactSeedValue n := by
  interval_cases n <;>
    norm_num [chExactPoly,chExactStep,chExactSeedPoly,chExactSeedValue,Nat.factorial,
      derivative_add,derivative_sub,derivative_mul,derivative_X_pow]

theorem ch_exact_actual_rw_table (n : ℕ) (hn : n ≤ 8) :
    physicalRWCoeff 6 n = (chExactRWValue n:ℂ)*chExactUnit^n := by
  rw [physicalRWCoeff,ch_exact_rw_function,ch_exact_taylor_formula]
  have hc : (((chExactPoly chExactRWPoly n).eval 1:ℚ):ℂ)/(n.factorial:ℂ) = (chExactRWValue n:ℂ) := by
    exact_mod_cast ch_exact_rw_evaluated n hn
  rw [hc]

theorem ch_exact_actual_seed_table (n : ℕ) (hn : n ≤ 8) :
    physicalTaylorCoeff (miracleSeed 6) n = (chExactSeedValue n:ℂ)*chExactUnit^n := by
  rw [ch_exact_seed_function,ch_exact_taylor_formula]
  have hc : (((chExactPoly chExactSeedPoly n).eval 1:ℚ):ℂ)/(n.factorial:ℂ) = (chExactSeedValue n:ℂ) := by
    exact_mod_cast ch_exact_seed_evaluated n hn
  rw [hc]

end RWZ
