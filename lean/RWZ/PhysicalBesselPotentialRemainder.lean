import RWZ.PhysicalBesselPotential

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Actual analytic quadratic factor away from the ramification point. -/
noncomputable def physicalOriginQuadratic (ρ : ℂ) : ℂ :=
  -physicalOriginPhase ρ/ρ^2

theorem physical_origin_quadratic_error (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    ‖physicalOriginQuadratic ρ-(1/2:ℂ)‖ ≤ ‖ρ‖ := by
  have hr : 0 < ‖ρ‖^2 := pow_pos (norm_pos_iff.mpr hρ0) _
  have he : physicalOriginQuadratic ρ-(1/2:ℂ) =
      -(physicalOriginPhase ρ+ρ^2/2)/ρ^2 := by
    unfold physicalOriginQuadratic
    field_simp
    ring
  rw [he,norm_div,norm_neg,norm_pow]
  apply (div_le_iff₀ hr).2
  have h := physical_origin_phase_cubic ρ hρ
  nlinarith only [h]

theorem physical_origin_quadratic_bounds (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    1/4 ≤ ‖physicalOriginQuadratic ρ‖ ∧ ‖physicalOriginQuadratic ρ‖ ≤ 3/4 := by
  have he := physical_origin_quadratic_error ρ hρ hρ0
  have hu := norm_add_le (physicalOriginQuadratic ρ-(1/2:ℂ)) (1/2:ℂ)
  rw [sub_add_cancel] at hu
  have hl := norm_sub_le (physicalOriginQuadratic ρ) (physicalOriginQuadratic ρ-(1/2:ℂ))
  rw [sub_sub_cancel] at hl
  norm_num at hu hl
  constructor <;> linarith

theorem physical_rw_phase_cleared_remainder (L : ℝ) (ρ : ℂ)
    (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    ‖ρ^4*(complexRWPotential L ρ-(3/4:ℂ)/(physicalOriginPhase ρ)^2)‖ ≤
      (|L+3|+|L|+60)*‖ρ‖ := by
  let g := physicalOriginQuadratic ρ
  have hb := physical_origin_quadratic_bounds ρ hρ hρ0
  have hge : ‖g-(1/2:ℂ)‖ ≤ ‖ρ‖ := physical_origin_quadratic_error ρ hρ hρ0
  have hg : g ≠ 0 := by
    intro he
    have hz : ‖g‖ = 0 := by rw [he,norm_zero]
    have h1 : 1/4 ≤ ‖g‖ := hb.1
    linarith
  have hgp : ‖g+(1/2:ℂ)‖ ≤ 5/4 := by
    have h := norm_add_le g (1/2:ℂ)
    norm_num at h
    linarith [hb.2]
  have hgi : ‖g⁻¹‖ ≤ 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/4) hb.1
    norm_num only [one_div,inv_div,inv_one,div_one] at h
    simpa only [norm_inv] using h
  have hsq : ‖g⁻¹‖^2 ≤ 16 := by nlinarith [norm_nonneg g⁻¹]
  have hphase : physicalOriginPhase ρ = -ρ^2*g := by
    dsimp [g,physicalOriginQuadratic]
    field_simp
  have hid : ρ^4*(complexRWPotential L ρ-(3/4:ℂ)/(physicalOriginPhase ρ)^2) =
      ((ρ-1)*((L:ℂ)*ρ-3)-3)+3*((g-(1/2:ℂ))*(g+(1/2:ℂ)))/g^2 := by
    rw [hphase]
    unfold complexRWPotential
    field_simp [hρ0,hg]
    ring
  have hprod : ‖g-(1/2:ℂ)‖*‖g+(1/2:ℂ)‖ ≤ ‖ρ‖*(5/4) :=
    mul_le_mul hge hgp (norm_nonneg _) (norm_nonneg _)
  have hc : ‖3*((g-(1/2:ℂ))*(g+(1/2:ℂ)))/g^2‖ ≤ 60*‖ρ‖ := by
    calc
      _ = 3*(‖g-(1/2:ℂ)‖*‖g+(1/2:ℂ)‖)*‖g⁻¹‖^2 := by
        simp only [div_eq_mul_inv,norm_mul,norm_pow,←inv_pow]
        norm_num
      _ ≤ 3*(‖ρ‖*(5/4))*16 := mul_le_mul
        (mul_le_mul_of_nonneg_left hprod (by norm_num)) hsq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hid]
  calc
    _ ≤ ‖(ρ-1)*((L:ℂ)*ρ-3)-3‖+‖3*((g-(1/2:ℂ))*(g+(1/2:ℂ)))/g^2‖ :=
      norm_add_le _ _
    _ ≤ (|L+3|+|L|)*‖ρ‖+60*‖ρ‖ :=
      add_le_add (rw_cleared_deviation L ρ (by linarith)) hc
    _ = _ := by ring

end RWZ
