import RWZ.SphericalSheetSeparationGeometry
import RWZ.SphericalSheetSeparationResidual

namespace RWZ
open Polynomial Complex Real Filter
open scoped Topology

noncomputable def sphericalSheetPerturbation (ell : ℕ) (ν : ℝ) (Z : ℂ) : ℂ :=
  lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^3*
    sphericalSheetResidualQuotient ell (-(ν:ℂ)*exteriorAnalyticRho Z)

/-- Uniform inverse-cube decay of the actual finite RW comparison residual
on each genuine vertical inverse-log sheet, including its compact segment.
No residual/ratio bound is a premise. -/
theorem spherical_sheet_actual_residual_majorant (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ Z : ℂ, Z.re=A →
        ‖sphericalSheetPerturbation ell ν Z‖ ≤ K/(1+|Z.im|)^3 := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨B,hB,he⟩ := spherical_sheet_actual_residual_quotient_bound ell A
  have hn : 0 < 1+1/c := by positivity
  refine ⟨((1+1/c)*B)/c^3,div_pos (mul_pos hn hB) (pow_pos hc _),?_⟩
  filter_upwards [he] with ν hν Z hZA
  have hZ : 0<Z.re := hZA.symm ▸ hA
  let r := exteriorAnalyticRho Z
  let t := 1+|Z.im|
  have ht : 0<t := by dsimp [t]; positivity
  have hl : c*t ≤ ‖r‖ := (hgeom Z hZA).1
  have hcn : c ≤ ‖r‖ := by dsimp [t] at hl; nlinarith [abs_nonneg Z.im]
  have hr : 0<‖r‖ := hc.trans_le hcn
  have hF : ‖lowFrequencyAmplitudeF r‖ ≤ 1+1/c := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖1/r‖ := norm_sub_le _ _
      _ = 1+1/‖r‖ := by simp [norm_div]
      _ ≤ _ := add_le_add_left (one_div_le_one_div_of_le hc hcn) _
  have hq := hν Z (Or.inl hZ) hZA
  have hp : (c*t)^3 ≤ ‖r‖^3 := pow_le_pow_left₀ (mul_pos hc ht).le hl _
  change ‖lowFrequencyAmplitudeF r/r^3*sphericalSheetResidualQuotient ell (-(ν:ℂ)*r)‖ ≤ _
  rw [norm_mul,norm_div,norm_pow]
  calc
    _ ≤ ((1+1/c)/‖r‖^3)*B :=
      mul_le_mul (div_le_div_of_nonneg_right hF (pow_pos hr _).le) hq
        (norm_nonneg _) (by positivity)
    _ ≤ ((1+1/c)/(c*t)^3)*B :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn.le (pow_pos (mul_pos hc ht) _) hp) hB.le
    _ = _ := by
      change ((1+1/c)/(c*t)^3)*B = ((1+1/c)*B/c^3)/t^3
      rw [mul_pow]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end RWZ
