import RWZ.SpecialFrequencyCHExactJets

namespace RWZ
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

noncomputable def chExactRWPoly : Polynomial ℚ := 6*X^2-9*X^3+3*X^4
noncomputable def chExactSeedPoly : Polynomial ℚ := C (4/7:ℚ)+C (3/7:ℚ)*X

theorem ch_exact_rw_function : physicalComplexRW 6 = chExactEval 0 chExactRWPoly := by
  funext z
  by_cases hz : physicalComplexRho z = 0
  · simp [physicalComplexRW,complexRWPotential,chExactEval,chExactRWPoly,hz]
  · dsimp [physicalComplexRW,complexRWPotential,chExactEval,chExactRWPoly]
    simp only [Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,
      map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
    field_simp [hz]
    <;> ring

theorem ch_exact_seed_function : miracleSeed 6 = chExactEval 0 chExactSeedPoly := by
  funext z
  dsimp [miracleSeed,chExactEval,chExactSeedPoly]
  simp only [Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,
    map_add,map_mul,aeval_C,aeval_X]
  norm_num
  ring

theorem ch_exact_rw_one : physicalRWCoeff 6 1 = -3*chExactUnit := by
  rw [physicalRWCoeff,ch_exact_rw_function,ch_exact_taylor_formula]
  norm_num [chExactPoly,chExactStep,chExactRWPoly,derivative_add,derivative_sub,
    derivative_mul,derivative_X_pow]

theorem ch_exact_rw_two : physicalRWCoeff 6 2 = -9*chExactUnit^2 := by
  rw [physicalRWCoeff,ch_exact_rw_function,ch_exact_taylor_formula]
  norm_num [chExactPoly,chExactStep,chExactRWPoly,derivative_add,derivative_sub,
    derivative_mul,derivative_X_pow]

end RWZ
