import RWZ.NIABankLimits

namespace RWZ.NIABankLimits
open Real Complex Set Filter Metric ExteriorJost NIAHighFrequency
open scoped Topology

theorem plus_bank_nonvacuous : NeBot (𝓝[rayDampingDomain 1] (-8:ℂ)) :=
  ContinuedUP.boundary_filter_nontrivial (Or.inl rfl)
    (by simp [damping,speed,Complex.mul_re])

theorem minus_bank_nonvacuous : NeBot (𝓝[rayDampingDomain (-1)] (-8:ℂ)) :=
  ContinuedUP.boundary_filter_nontrivial (Or.inr rfl)
    (by simp [damping,speed,Complex.mul_re])

theorem zero_bank_is_empty : rayDampingDomain 0=∅ := by
  ext s
  simp [rayDampingDomain,damping,speed]

theorem zero_bank_cannot_certify_limit (s : ℂ) : ¬NeBot (𝓝[rayDampingDomain 0] s) := by
  rw [zero_bank_is_empty,nhdsWithin_empty]
  exact not_neBot.mpr rfl

theorem coincident_frequency_wrong_sign_rejected :
    (2:ℂ)*3/((-2)*(-8)*5)-(2:ℂ)*1/((-2)*(-8)*5)≠(-1/20:ℂ) := by norm_num

end RWZ.NIABankLimits
