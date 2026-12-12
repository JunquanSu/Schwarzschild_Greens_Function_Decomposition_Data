import RWZ.SpecialFrequencyMiracleConsequence

namespace RWZ
open Finset

theorem miracle_control_ell_two_dictionary :
    darbouxGamma 6 = 4 ∧ (8:ℝ) = 2*darbouxGamma 6 := by
  norm_num [darbouxGamma]

theorem miracle_control_actual_N8 : physicalFrobeniusResidue (physicalRWCoeff 6) 8 = 0 ∧
    physicalSourceResidue (physicalRWCoeff 6) 8 = 0 := miracle_ell_two_N8

/-- An independent formal countermodel to the invalid inference that zero
obstruction selects a zero resonant seed coefficient. This is the FREE
equation, not a claim about a raw physical RW value at the pole. -/
def miracleFreeSeedCoeff (m : ℕ) : ℂ := if m = 0 then 1 else if m = 8 then 1 else 0

theorem miracle_free_seed_recurrence (m : ℕ) (hm : 0 < m) :
    (m:ℂ)*((m:ℂ)-8)*miracleFreeSeedCoeff m =
      (0:ℂ)+∑ l ∈ Ico 1 m, (0:ℂ)*miracleFreeSeedCoeff l := by
  by_cases h8 : m = 8
  · subst m; norm_num
  · simp only [miracleFreeSeedCoeff,if_neg (ne_of_gt hm),if_neg h8,mul_zero,
      zero_mul,sum_const_zero,add_zero]

theorem miracle_free_zero_obstruction_nonzero_resonant_seed :
    physicalFrobeniusResidue (fun _ => 0) 8 = 0 ∧ miracleFreeSeedCoeff 8 = 1 := by
  have h := miracle_residue_of_seed_recurrence (fun _ => 0) miracleFreeSeedCoeff 8
    (by norm_num) (by norm_num [miracleFreeSeedCoeff]) miracle_free_seed_recurrence
  exact ⟨h.1,by norm_num [miracleFreeSeedCoeff]⟩

end RWZ
