import RWZ.SphericalSheetComparisonReference

namespace RWZ.SphericalSheetComparison
open Polynomial Complex Real Filter
open scoped Topology

theorem actual_radial_order (A : ℝ) (hA : 0<A) :
    ∃ D : ℝ, 1≤D ∧ ∀ Z W : ℂ, Z.re=A → W.re=A → |Z.im|≤|W.im| →
      ‖exteriorAnalyticRho Z‖ ≤ D*‖exteriorAnalyticRho W‖ := by
  obtain ⟨c,C,hc,hC,he⟩ := spherical_sheet_actual_radial_comparable A hA
  refine ⟨max 1 (C/c),le_max_left _ _,?_⟩
  intro Z W hZ hW hZW
  have hlo := (he W hW).1
  have hh : 1+|W.im| ≤ ‖exteriorAnalyticRho W‖/c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hlo
  calc
    _ ≤ C*(1+|Z.im|) := (he Z hZ).2
    _ ≤ C*(1+|W.im|) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ ≤ C*(‖exteriorAnalyticRho W‖/c) := mul_le_mul_of_nonneg_left hh hC.le
    _ = (C/c)*‖exteriorAnalyticRho W‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem radial_unit_order (ν x y D : ℝ) (hν : 0≤ν)
    (hx : 0<x) (hy : 0<y) (hD : 1≤D) (hxy : x≤D*y) :
    ν+1/y ≤ D*(ν+1/x) := by
  have hh : 1/y ≤ D/x := (div_le_div_iff₀ hy hx).mpr (by simpa using hxy)
  calc
    _ ≤ D*ν+D/x := add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hν) hh
    _ = _ := by ring

/-- SAME explicit reference ratio, bounded on both actual vertical
directions by radial order. No reference, root-gap or kernel bound premise. -/
theorem actual_reference_ratio (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ Z W : ℂ, Z.re=A → W.re=A → |Z.im|≤|W.im| →
        ‖reference ell ν W/reference ell ν Z‖ ≤ B := by
  obtain ⟨c,S,hc,hS,he⟩ := actual_reference_norms ell A hA
  obtain ⟨D,hD,horder⟩ := actual_radial_order A hA
  have hD0 : 0<D := by linarith
  let B := (S/c)*D^ell
  have hB : 0<B := mul_pos (div_pos hS hc) (pow_pos hD0 _)
  refine ⟨B,hB,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with ν hν hν0 Z W hZA hWA hZW
  have hνpos : 0<ν := hν0
  have hZ : 0<Z.re := hZA.symm ▸ hA
  have hW : 0<W.re := hWA.symm ▸ hA
  let x := ‖exteriorAnalyticRho Z‖
  let y := ‖exteriorAnalyticRho W‖
  have hx : 0<x := norm_pos_iff.mpr
    (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ)).1)
  have hy : 0<y := norm_pos_iff.mpr
    (exterior_slit_rho_ne_zero (exterior_analytic_inverse W (Or.inl hW)).1)
  have hbase : 0<ν+1/x := by positivity
  have hp := pow_le_pow_left₀ (show 0≤ν+1/y by positivity)
    (radial_unit_order ν x y D hνpos.le hx hy hD (horder Z W hZA hWA hZW)) ell
  have hl := (hν Z hZA).1
  have hu := (hν W hWA).2
  have hnorm : 0<‖reference ell ν Z‖ :=
    lt_of_lt_of_le (mul_pos (mul_pos hc (Real.exp_pos _)) (pow_pos hbase ell)) hl
  rw [norm_div]
  apply (div_le_iff₀ hnorm).mpr
  calc
    _ ≤ S*Real.exp (ν*A)*(ν+1/y)^ell := hu
    _ ≤ S*Real.exp (ν*A)*(D*(ν+1/x))^ell :=
      mul_le_mul_of_nonneg_left hp (mul_pos hS (Real.exp_pos _)).le
    _ = B*(c*Real.exp (ν*A)*(ν+1/x)^ell) := by
      dsimp [B]
      rw [mul_pow]
      field_simp [hc.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hB.le

end RWZ.SphericalSheetComparison
