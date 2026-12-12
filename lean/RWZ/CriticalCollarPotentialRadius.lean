import RWZ.CriticalCollarPotential

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Explicit geometric cutoff; it is proved sufficient, not fitted. -/
noncomputable def criticalCollarRadiusCutoff (ε a : ℝ) : ℝ :=
  max (max 1 (2*a)) ((1+2/ε)^2)

theorem critical_collar_radius_cutoff {ε a R : ℝ} (hε : 0 < ε)
    (hR : criticalCollarRadiusCutoff ε a ≤ R) :
    0 < R ∧ 2*a ≤ R ∧ (1+sqrt R)/R < ε := by
  have h1 : 1 ≤ R := (le_max_left 1 (2*a)).trans
    ((le_max_left (max 1 (2*a)) ((1+2/ε)^2)).trans hR)
  have ha : 2*a ≤ R := (le_max_right 1 (2*a)).trans
    ((le_max_left (max 1 (2*a)) ((1+2/ε)^2)).trans hR)
  have hsq : (1+2/ε)^2 ≤ R := (le_max_right (max 1 (2*a)) ((1+2/ε)^2)).trans hR
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one h1
  have hr : 1+2/ε ≤ sqrt R := le_sqrt_of_sq_le hsq
  have hs : 1 ≤ sqrt R := by
    simpa using sqrt_le_sqrt h1
  have h2 : 2 < ε*sqrt R := by
    have hh := mul_le_mul_of_nonneg_left hr hε.le
    have he : ε*(1+2/ε)=ε+2 := by field_simp
    rw [he] at hh
    linarith
  refine ⟨hp,ha,?_⟩
  apply (div_lt_iff₀ hp).mpr
  have hmul := mul_lt_mul_of_pos_right h2 (sqrt_pos.mpr hp)
  have he : ε*sqrt R*sqrt R=ε*R := by
    rw [mul_assoc,← sq,sq_sqrt hp.le]
  rw [he] at hmul
  linarith only [hmul,hs]

/-- Fully automatic spatial cutoff for the actual coefficient on every
closed frequency disk. The cutoff is independent of ell and t. -/
theorem critical_collar_actual_coefficient_eventual (a : ℝ) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ (R : ℝ), R0 ≤ R →
      ∀ (ell : ℕ) (s : ℂ) (t : ℝ), ‖s+(R:ℂ)‖ ≤ a → |t| ≤ sqrt R →
        ‖criticalCollarCoefficient ell s R t‖ ≤
          (sqrt 2 * criticalBesselConstant ell / sqrt R) /
            (‖criticalCollarScaled s R t‖ * sqrt ‖criticalCollarScaled s R t‖) := by
  obtain ⟨ε,hε,hb⟩ := critical_collar_actual_coefficient
  refine ⟨criticalCollarRadiusCutoff ε a,?_,?_⟩
  · exact (critical_collar_radius_cutoff hε le_rfl).1
  · intro R hR ell s t hDisk ht
    obtain ⟨hp,ha,hs⟩ := critical_collar_radius_cutoff hε hR
    exact hb ell s a R t hp ha hDisk ht hs

end RWZ
