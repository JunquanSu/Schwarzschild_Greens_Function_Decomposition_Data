import RWZ.LowFrequencyActualUP
import RWZ.StaticHorizonPolarControls

namespace RWZ
open Filter
open scoped Topology

theorem low_frequency_actual_rw_ell2_state :
    (canonicalHorizon (physicalRWExpansion 6) 0 2,
      deriv (canonicalHorizon (physicalRWExpansion 6) 0) 2) = (8,6) := by
  have hv := static_horizon_ell2_canonical
  have hd := low_frequency_actual_static_derivative .axial 2 (by decide) 2
  rw [static_infinity_rw_first_formula] at hd
  rw [static_horizon_ell2_polynomial] at hd
  norm_num [staticInfinityExpansion,static_polar_rho_two,multipoleL,
    Polynomial.derivative_pow] at hd
  apply Prod.ext
  · change canonicalHorizon (physicalRWExpansion 6) 0 2 = 8
    have hval := congrFun hv 2
    norm_num [static_polar_rho_two] at hval
    exact hval
  · exact hd

theorem low_frequency_actual_polar_ell2_value :
    canonicalHorizon (staticInfinityExpansion .polar 2 (by decide)) 0 2 = (106/11:ℂ) := by
  rw [static_infinity_actual_horizon]
  norm_num [staticInfinityHorizon,static_polar_rho_two,static_polar_ell2_value]

theorem low_frequency_actual_wrong_derivative_rejected :
    deriv (canonicalHorizon (physicalRWExpansion 6) 0) 2 ≠ -6 := by
  have h := congrArg Prod.snd low_frequency_actual_rw_ell2_state
  change deriv (canonicalHorizon (physicalRWExpansion 6) 0) 2 = 6 at h
  rw [h]
  norm_num

theorem low_frequency_actual_wrong_parity_rejected :
    canonicalHorizon (staticInfinityExpansion .polar 2 (by decide)) 0 2 ≠ 8 := by
  rw [low_frequency_actual_polar_ell2_value]
  norm_num

theorem low_frequency_actual_ell2_limit :
    Tendsto (fun s : ℂ => (canonicalHorizon (physicalRWExpansion 6) s 2,
      deriv (canonicalHorizon (physicalRWExpansion 6) s) 2)) (𝓝 0) (𝓝 (8,6)) := by
  have h := low_frequency_actual_rw_static_limit 2 (by decide) 2
  rw [static_horizon_ell2_polynomial] at h
  norm_num [static_polar_rho_two,multipoleL,Polynomial.derivative_pow] at h
  exact h

theorem low_frequency_actual_up_ell2_constant : lowFrequencyActualUPConstant 2 = 3 := by
  norm_num [lowFrequencyActualUPConstant,Nat.doubleFactorial]

theorem low_frequency_actual_up_ell3_constant : lowFrequencyActualUPConstant 3 = 15 := by
  norm_num [lowFrequencyActualUPConstant,Nat.doubleFactorial]

theorem low_frequency_actual_up_transfer_zero (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) : lowFrequencyActualUPTransferDefect p ell 0 X = 0 := by
  simp only [lowFrequencyActualUPTransferDefect,
    low_frequency_actual_static_up_transport p ell hell X,sub_self,smul_zero]

theorem low_frequency_actual_up_wrong_normalization_rejected :
    lowFrequencyActualUPConstant 2 ≠ 1 := by
  rw [low_frequency_actual_up_ell2_constant]
  norm_num

theorem low_frequency_actual_up_negative_axis_odd_sign : (-((1:ℝ):ℂ))^3 = -1 := by
  norm_num

end RWZ
