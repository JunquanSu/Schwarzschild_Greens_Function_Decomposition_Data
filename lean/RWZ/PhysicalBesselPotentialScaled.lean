import RWZ.PhysicalBesselPotentialRemainder

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem physical_rw_phase_weighted_remainder (L : ℝ) (ρ : ℂ)
    (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    ‖physicalOriginPhase ρ‖*sqrt ‖physicalOriginPhase ρ‖*
      ‖complexRWPotential L ρ-(3/4:ℂ)/(physicalOriginPhase ρ)^2‖ ≤ |L+3|+|L|+60 := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hb := (physical_origin_phase_bounds ρ hρ).2
  have hb' : ‖physicalOriginPhase ρ‖ ≤ ‖ρ‖^2 := by nlinarith [sq_nonneg ‖ρ‖]
  have hs : sqrt ‖physicalOriginPhase ρ‖ ≤ ‖ρ‖ :=
    sqrt_le_iff.mpr ⟨le_of_lt hr,hb'⟩
  have hw : ‖physicalOriginPhase ρ‖*sqrt ‖physicalOriginPhase ρ‖ ≤ ‖ρ‖^3 := by
    calc
      _ ≤ ‖ρ‖^2*‖ρ‖ := mul_le_mul hb' hs (sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hc := physical_rw_phase_cleared_remainder L ρ hρ hρ0
  rw [norm_mul,norm_pow] at hc
  calc
    _ ≤ ‖ρ‖^3*‖complexRWPotential L ρ-(3/4:ℂ)/(physicalOriginPhase ρ)^2‖ :=
      mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ ≤ _ := by
      apply (mul_le_mul_left hr).mp
      nlinarith only [hc]

/-- Actual scaled RW potential minus the exact Bessel principal part. -/
noncomputable def physicalBesselPerturbation (L : ℝ) (ν ρ : ℂ) : ℂ :=
  complexRWPotential L ρ/ν^2-(3/4:ℂ)/(ν*physicalOriginPhase ρ)^2

theorem physical_bessel_perturbation_identity (L : ℝ) (ν ρ : ℂ)
    (hν : ν ≠ 0) (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    physicalBesselPerturbation L ν ρ =
      (complexRWPotential L ρ-(3/4:ℂ)/(physicalOriginPhase ρ)^2)/ν^2 := by
  have hh := physical_origin_phase_ne_zero ρ hρ hρ0
  unfold physicalBesselPerturbation
  field_simp
  ring

/-- A physical perturbation bound, with no desired remainder premise. -/
theorem physical_bessel_perturbation_weighted (L : ℝ) (ν ρ : ℂ)
    (hν : ν ≠ 0) (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    ‖ν*physicalOriginPhase ρ‖*sqrt ‖ν*physicalOriginPhase ρ‖*
      ‖physicalBesselPerturbation L ν ρ‖ ≤ (|L+3|+|L|+60)/sqrt ‖ν‖ := by
  have hn : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hs : 0 < sqrt ‖ν‖ := sqrt_pos.2 hn
  have he : (sqrt ‖ν‖)^2 = ‖ν‖ := sq_sqrt (norm_nonneg _)
  have hid : ‖ν*physicalOriginPhase ρ‖*sqrt ‖ν*physicalOriginPhase ρ‖*
      ‖physicalBesselPerturbation L ν ρ‖ =
      (‖physicalOriginPhase ρ‖*sqrt ‖physicalOriginPhase ρ‖*
        ‖complexRWPotential L ρ-(3/4:ℂ)/(physicalOriginPhase ρ)^2‖)/sqrt ‖ν‖ := by
    rw [physical_bessel_perturbation_identity L ν ρ hν hρ hρ0,
      norm_mul,norm_div,norm_pow,sqrt_mul (norm_nonneg ν)]
    field_simp
    calc
      _ = (‖physicalOriginPhase ρ‖*sqrt ‖physicalOriginPhase ρ‖*
          ‖complexRWPotential L ρ-3/(4*(physicalOriginPhase ρ)^2)‖)*
          (‖ν‖*(sqrt ‖ν‖)^2) := by ring
      _ = _ := by rw [he]; ring
  rw [hid]
  exact div_le_div_of_nonneg_right (physical_rw_phase_weighted_remainder L ρ hρ hρ0)
    (le_of_lt hs)

theorem physical_bessel_perturbation_bound (L : ℝ) (ν ρ : ℂ)
    (hν : ν ≠ 0) (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    ‖physicalBesselPerturbation L ν ρ‖ ≤ (|L+3|+|L|+60)/
      (sqrt ‖ν‖*(‖ν*physicalOriginPhase ρ‖*sqrt ‖ν*physicalOriginPhase ρ‖)) := by
  have hs := physical_bessel_perturbation_weighted L ν ρ hν hρ hρ0
  have hn : 0 < ‖ν*physicalOriginPhase ρ‖ := norm_pos_iff.mpr
    (mul_ne_zero hν (physical_origin_phase_ne_zero ρ hρ hρ0))
  have hpos : 0 < ‖ν*physicalOriginPhase ρ‖*sqrt ‖ν*physicalOriginPhase ρ‖ :=
    mul_pos hn (sqrt_pos.2 hn)
  apply (le_div_iff₀ (mul_pos (sqrt_pos.2 (norm_pos_iff.mpr hν)) hpos)).2
  have h := (le_div_iff₀ (sqrt_pos.2 (norm_pos_iff.mpr hν))).mp hs
  nlinarith only [h]

end RWZ
