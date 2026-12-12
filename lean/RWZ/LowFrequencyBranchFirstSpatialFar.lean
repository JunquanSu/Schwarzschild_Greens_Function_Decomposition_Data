import RWZ.LowFrequencyBranchFirstSpatialFarHorizontal

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

/-- The SAME actual common zero profile has a uniform SPATIAL
inverse-radius error on the whole RHP outside an automatic disk.
This is not a fixed-A vertical estimate or a frequency-angle bound. -/
theorem actual_common_profile_uniform_spatial_far (ell : ℕ) (hell : 2≤ell) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖Forcing.commonZeroRatio ell Z-1‖≤C/‖exteriorAnalyticRho Z‖ := by
  have hB := growth_pos ell
  obtain ⟨R0,hR0,hgeom⟩ := actual_spatial_far_threshold ell
  obtain ⟨R1,hR1,hid⟩ := actual_canonical_whole_exterior ell hell
  let R := max (max R0 R1) (8*growth ell+1)
  have hR : 0<R := hR0.trans_le ((le_max_left R0 R1).trans (le_max_left _ _))
  refine ⟨R,2*growth ell,hR,by positivity,fun Z hZ hnorm => ?_⟩
  have h0 : R0≤‖Z‖ := (le_max_left R0 R1).trans ((le_max_left _ _).trans hnorm)
  have h1 : R1≤‖Z‖ := (le_max_right R0 R1).trans ((le_max_left _ _).trans hnorm)
  have hn := (hgeom Z hZ h0).2
  have hb : 2*growth ell≤‖exteriorAnalyticRho Z‖ := by
    have hh := (le_max_right (max R0 R1) (8*growth ell+1)).trans hnorm
    nlinarith [growth_pos ell]
  have hr : exteriorAnalyticRho Z≠0 := exterior_slit_rho_ne_zero
    (exterior_analytic_inverse Z (Or.inl hZ)).1
  have hz : ‖(exteriorAnalyticRho Z)⁻¹‖≤1/(2*growth ell) := by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0<2*growth ell) hb
  have he : Forcing.commonZeroRatio ell Z=profile ell (exteriorAnalyticRho Z)⁻¹ := by
    dsimp only [Forcing.commonZeroRatio]
    rw [←(hid Z hZ h1).1]
    dsimp only [value,radialValue]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hr)
  rw [he]
  have hh := actual_profile_linear_bound ell hell hz
  simpa only [norm_inv,div_eq_mul_inv] using hh

end RWZ.LowFrequencyBranchFirst.SpatialFar
