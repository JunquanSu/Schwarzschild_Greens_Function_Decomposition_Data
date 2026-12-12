import RWZ.FrequencyContourMeromorphicPoles

namespace RWZ.FrequencyContourMeromorphic.Controls
open Set Filter Complex
open scoped Topology

noncomputable def poleModel (z : ℂ) : ℂ := 1/z
noncomputable def clearedDenominator (z : ℂ) : ℂ := z

theorem known_pole_meromorphic : MeromorphicAt poleModel 0 :=
  (MeromorphicAt.const 1 0).div' (MeromorphicAt.id 0)

theorem known_literal_pole_value : poleModel 0 = 0 := by simp [poleModel]

/-- With field totalization, clearing by one power need not assign the
correct central finite part. Two powers give an actual analytic function. -/
theorem known_second_power_clears :
    AnalyticAt ℂ (fun z => z^2 * poleModel z) 0 := by
  have he : (fun z : ℂ => z^2*poleModel z) = id := by
    funext z
    by_cases hz : z=0
    · simp [hz,poleModel]
    · dsimp [poleModel]
      field_simp
      ring
  rw [he]
  exact analyticAt_id

theorem known_cleared_center_zero : clearedDenominator 0 = 0 := rfl

theorem known_cleared_not_identically_zero : clearedDenominator 1 ≠ 0 := by
  norm_num [clearedDenominator]

theorem known_nonremovable_numerator (z : ℂ) (hz : z≠0) :
    (1/z)*z-1*0 = 1 := by field_simp

theorem known_pole_point : poleModel 2 = (1/2:ℂ) := rfl

theorem known_cancelled_quotient : (2:ℂ)/2 = 1 := by norm_num

theorem known_multiple_pole : (1:ℂ)/(2^3) = 1/8 := by norm_num

theorem known_AS_obstruction_zero :
    physicalSourceResidue (physicalRWCoeff (multipoleL 2)) (removableASIndex 2) = 0 :=
  (removable_integer_ell_obstruction_zero 2 (by decide)).2

theorem known_actual_AS_retained (p : Parity) (σ : ℝ) :
    darbouxGamma (multipoleL 2) ∈ possibleCutPoles p 2 (by decide) σ :=
  actual_AS_retained p 2 (by decide) σ

theorem known_both_bank_framework (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε R : ℝ} (hε : 0<ε) :
    (∃ F : Finset ℝ, ∀ ν ∈ Icc ε R, ν ∈ F ↔ ν ∈ possibleCutPoles p ell hell 1) ∧
    (∃ F : Finset ℝ, ∀ ν ∈ Icc ε R, ν ∈ F ↔ ν ∈ possibleCutPoles p ell hell (-1)) := by
  obtain ⟨F,hF,_⟩ := actual_finite_cut_framework p ell hell (Or.inl rfl) (R:=R) hε
  obtain ⟨G,hG,_⟩ := actual_finite_cut_framework p ell hell (Or.inr rfl) (R:=R) hε
  exact ⟨⟨F,hF⟩,⟨G,hG⟩⟩

end RWZ.FrequencyContourMeromorphic.Controls
