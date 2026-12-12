import RWZ.LowFrequencyBranchFirstSeedInfinity

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

noncomputable def seedFormula (ell : ℕ) (C Z : ℂ) : ℂ :=
  C+SpatialForcing.firstForcingInfinity ell 0-SpatialForcing.regularForcingPrimitive ell 0 Z+
    (radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) 0)*
      (firstInfinity ell-basisPrimitive ell 2 (-1) 0 Z)+
    (SpatialForcing.radialLogPrimitive (2*ell) (exteriorAnalyticRho Z)-
      SpatialForcing.radialLogPrimitive (2*ell) 0)*
      (secondInfinity ell-basisPrimitive ell 0 0 (-2) Z)-Complex.log (exteriorAnalyticRho Z)

theorem actual_seed_finite_formula (ell : ℕ) (hell : 2≤ell) (C : ℂ) {Z : ℂ} (hZ : 0<Z.re) :
    Matched.spatialSeed ell C Z=seedFormula ell C Z := by
  unfold Matched.spatialSeed seedFormula
  rw [actual_anchor_infinity_decomposition ell hell (exteriorAnalyticRho Z) 0,
    actual_anchor_primitive_decomposition ell hell (exteriorAnalyticRho Z) 0 hZ]
  ring

theorem actual_seed_formula_analytic (ell : ℕ) (hell : 2≤ell) (C : ℂ) :
    AnalyticOnNhd ℂ (seedFormula ell C) {Z:ℂ | 0<Z.re} := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hS
  intro Z hZ
  have hi := exterior_analytic_inverse Z (Or.inl hZ)
  have hρ := low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ)
  have hB := ((radial_primitive_derivative (2*ell) hi.1).comp Z hρ).differentiableAt
  have hC := ((SpatialForcing.radial_log_primitive_derivative (2*ell) hi.1).comp Z hρ).differentiableAt
  have hP0 := (SpatialForcing.actual_regular_forcing_primitive_derivative ell hell 0 hZ).differentiableAt
  have hP1 := (actual_basis_primitive_derivative ell hell 2 (-1) 0 hZ).differentiableAt
  have hP2 := (actual_basis_primitive_derivative ell hell 0 0 (-2) hZ).differentiableAt
  have hslit : exteriorAnalyticRho Z∈Complex.slitPlane := by
    rcases hi.1 with hp|hp
    · left
      simp only [Complex.sub_re,Complex.one_re] at hp
      linarith
    · right
      simpa only [Complex.sub_im,Complex.one_im,sub_zero] using hp
  have hl := ((Complex.hasDerivAt_log hslit).comp Z hρ).differentiableAt
  exact (((((differentiableAt_const (C+SpatialForcing.firstForcingInfinity ell 0)).sub hP0).add
    ((hB.sub_const _).mul (hP1.const_sub _))).add
      ((hC.sub_const _).mul (hP2.const_sub _))).sub hl).differentiableWithinAt

/-- The actual common frequency-limit seed is holomorphic in its
moving spatial anchor. The finite affine infinity dictionary discharges
the dependence that fixed-anchor analyticity alone would leave open. -/
theorem actual_diagonal_seed_analytic (ell : ℕ) (hell : 2≤ell) (C : ℂ) :
    AnalyticOnNhd ℂ (Matched.spatialSeed ell C) {Z:ℂ | 0<Z.re} := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hS
  exact (actual_seed_formula_analytic ell hell C).differentiableOn.congr
    (fun Z hZ => actual_seed_finite_formula ell hell C hZ)

end RWZ.LowFrequencyBranchFirst.SeedBasis
