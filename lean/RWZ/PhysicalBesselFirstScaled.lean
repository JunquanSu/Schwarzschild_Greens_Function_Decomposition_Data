import RWZ.PhysicalBesselFirstVariationRemainder
import RWZ.PhysicalBesselExteriorPotential

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalBesselFirstTerm (L ν : ℝ) (s : ℂ) : ℂ :=
  (1-(L:ℂ))/(ν:ℂ)^2/(physicalBesselExteriorRoot ν s)^3

theorem physical_bessel_first_scaled_exterior (ell : ℕ) :
    ∃ B ξ : ℝ, 0 < B ∧ 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ∀ s : ℂ,
      0 < s.re → ‖s‖ < ξ^2*ν/2 →
      (ν*sqrt ν*sqrt ‖s‖)*
        ‖exteriorPotential .axial ell ((π:ℂ)*Complex.I+s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2)-
          physicalBesselFirstTerm (multipoleL ell) ν s‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := physical_bessel_actual_laurent_remainder (multipoleL ell)
  obtain ⟨δ,hδ,hregion⟩ := Metric.mem_nhdsWithin_iff.mp hb
  let ξ := min physicalBesselExteriorRadius δ
  have hξ : 0 < ξ := lt_min physical_bessel_exterior_radius_pos hδ
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro ν hν s hs hcut
  let w := physicalBesselExteriorRoot ν s
  let ρ := physicalOriginInverse w
  let V := complexRWPotential (multipoleL ell) ρ
  have hν0 : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hν)
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hw0 : w ≠ 0 := (physical_bessel_exterior_root_cone ν s hν hs).1
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hξle : ξ ≤ physicalBesselExteriorRadius := min_le_left _ _
  have hbase : ‖s‖ < physicalBesselExteriorRadius^2*ν/2 := by
    have hsq : ξ^2 ≤ physicalBesselExteriorRadius^2 := by nlinarith [physical_bessel_exterior_radius_pos]
    nlinarith
  have hnorm : ‖w‖^2 = 2*‖s‖/ν := physical_bessel_exterior_root_norm ν s hν hs
  have hwsmall : ‖w‖ < ξ := by
    have hsq : ‖w‖^2 < ξ^2 := by
      rw [hnorm]
      apply (div_lt_iff₀ hν).2
      linarith
    nlinarith
  have hR : ‖V-3/w^4-(1-(multipoleL ell:ℂ))/w^3‖ ≤ B/‖w‖ :=
    hregion ⟨by simpa only [mem_ball,dist_zero_right] using hwsmall.trans_le (min_le_right _ _),hw0⟩
  have hX : 0 < ((π:ℂ)*Complex.I+s/(ν:ℂ)).re := by
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,zero_add,
      Complex.div_ofReal_re] using div_pos hs hν
  have hV : exteriorPotential .axial ell ((π:ℂ)*Complex.I+s/(ν:ℂ)) = V := by
    unfold exteriorPotential
    rw [exterior_analytic_rho_right _ hX,←physical_bessel_exterior_inverse_identity ν s hν hs hbase]
    rfl
  have hw4 : w^4 = 4*s^2/(ν:ℂ)^2 := by
    calc
      _ = (w^2)^2 := by ring
      _ = _ := by rw [physical_bessel_exterior_root_square ν s hν hs]; ring
  have hid : exteriorPotential .axial ell ((π:ℂ)*Complex.I+s/(ν:ℂ))/(ν:ℂ)^2-3/(4*s^2)-
      physicalBesselFirstTerm (multipoleL ell) ν s =
      (V-3/w^4-(1-(multipoleL ell:ℂ))/w^3)/(ν:ℂ)^2 := by
    rw [hV]
    unfold physicalBesselFirstTerm
    change V/(ν:ℂ)^2-3/(4*s^2)-(1-(multipoleL ell:ℂ))/(ν:ℂ)^2/w^3 = _
    rw [hw4]
    field_simp [hν0,hs0,hw0]
    ring
  have hνs : (sqrt ν)^2 = ν := sq_sqrt hν.le
  have hss : (sqrt ‖s‖)^2 = ‖s‖ := sq_sqrt (norm_nonneg _)
  have hns : ν*‖w‖^2 = 2*‖s‖ := by
    nlinarith only [(eq_div_iff (ne_of_gt hν)).mp hnorm]
  have hden0 : sqrt ν*sqrt ‖s‖ ≤ ν*‖w‖ := by
    have hsq : (sqrt ν*sqrt ‖s‖)^2 ≤ (ν*‖w‖)^2 := by
      rw [mul_pow,hνs,hss,mul_pow]
      nlinarith [norm_nonneg s]
    exact (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (mul_nonneg hν.le hr.le)).mp hsq
  have hden : ν*sqrt ν*sqrt ‖s‖ ≤ ν^2*‖w‖ := by
    have h := mul_le_mul_of_nonneg_left hden0 hν.le
    nlinarith only [h]
  have hRmul := (le_div_iff₀ hr).mp hR
  rw [hid]
  calc
    _ ≤ (ν^2*‖w‖)*‖(V-3/w^4-(1-(multipoleL ell:ℂ))/w^3)/(ν:ℂ)^2‖ :=
      mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    _ = ‖w‖*‖V-3/w^4-(1-(multipoleL ell:ℂ))/w^3‖ := by
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
      field_simp
      ring
    _ ≤ B := by nlinarith only [hRmul]

end RWZ
