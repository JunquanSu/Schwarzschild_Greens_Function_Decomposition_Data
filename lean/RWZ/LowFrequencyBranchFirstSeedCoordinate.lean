import RWZ.LowFrequencyBranchFirstSeedRadial

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

theorem radial_to_coordinate_power (m : ℕ) {f : ℂ→ℂ}
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖f Z‖≤D/‖exteriorAnalyticRho Z‖^m) :
    ∃ R C : ℝ,8<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → ‖f Z‖≤C/‖Z‖^m := by
  obtain ⟨R0,D,hR0,hD,hbound⟩ := hb
  obtain ⟨R1,hR1,hgeom⟩ := SpatialForcing.actual_spatial_far_log_geometry
  refine ⟨max R0 R1,D*2^m,lt_of_lt_of_le hR1 (le_max_right _ _),by positivity,fun Z hZ hnorm => ?_⟩
  have hg := (hgeom Z hZ ((le_max_right _ _).trans hnorm)).1
  have hZp : 0<‖Z‖ := (by linarith : (0:ℝ)<R1).trans_le ((le_max_right _ _).trans hnorm)
  calc
    _ ≤ D/‖exteriorAnalyticRho Z‖^m := hbound Z hZ ((le_max_left _ _).trans hnorm)
    _ ≤ D/(‖Z‖/2)^m := div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hg m)
    _ = (D*2^m)/‖Z‖^m := by rw [div_pow,div_div_eq_mul_div]

theorem actual_first_basis_coordinate_bound (ell : ℕ) (hell : 2≤ell) :
    ∃ R C : ℝ,8<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖firstBasis ell Z‖≤C/‖Z‖^(2*ell+2) :=
  radial_to_coordinate_power (2*ell+2) (actual_basis_uniform_radial_bound ell hell 2 (-1) 0)

theorem actual_second_basis_coordinate_bound (ell : ℕ) (hell : 2≤ell) :
    ∃ R C : ℝ,8<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖secondBasis ell Z‖≤C/‖Z‖^(2*ell+3) :=
  radial_to_coordinate_power (2*ell+3) (actual_second_basis_radial_bound ell hell (-2))

end RWZ.LowFrequencyBranchFirst.SeedBasis
