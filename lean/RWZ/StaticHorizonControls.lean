import RWZ.StaticHorizon

namespace RWZ
open Polynomial
set_option maxHeartbeats 1000000

theorem static_horizon_ell2_polynomial : staticRWHorizonPolynomial 2 = X^3 := by
  norm_num [staticRWHorizonPolynomial,staticRWPolynomial,staticHorizonAux,staticHorizonCoeff]

theorem static_horizon_ell3_polynomial : staticRWHorizonPolynomial 3 = 6*X^4-5*X^3 := by
  norm_num [staticRWHorizonPolynomial,staticRWPolynomial,staticHorizonAux,staticHorizonCoeff,
    Finset.sum_range_succ]
  simp only [map_ofNat]
  ring

theorem static_horizon_ell3_canonical (x : ℝ) :
    canonicalHorizon (physicalRWExpansion 12) 0 x =
      ((6*(exteriorRho x)^4-5*(exteriorRho x)^3:ℝ):ℂ) := by
  have h := static_rw_canonical_ell 3 (by decide) x
  rw [static_horizon_ell3_polynomial] at h
  norm_num [multipoleL] at h
  simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] using h

theorem static_horizon_wrong_ell3_sign_rejected :
    (6*(X:ℝ[X])^4+5*X^3).eval 1 ≠ 1 := by norm_num

theorem static_horizon_missing_normalization_rejected :
    ((X:ℝ[X])^4-C (5/6:ℝ)*X^3).eval 1 ≠ 1 := by norm_num

theorem static_horizon_wrong_potential_sign_rejected :
    (2:ℝ)^2*(2-1)*(6*2)+2*(3*2^2)-(6*2+3)*2^3 ≠ 0 := by norm_num

theorem static_horizon_ell2_value_control :
    (staticRWHorizonPolynomial 2).eval 2 = 8 := by rw [static_horizon_ell2_polynomial]; norm_num

theorem static_horizon_ell3_value_control :
    (staticRWHorizonPolynomial 3).eval 2 = 56 := by rw [static_horizon_ell3_polynomial]; norm_num

end RWZ
