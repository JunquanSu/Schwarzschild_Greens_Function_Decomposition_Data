import RWZ.LowFrequencyBranchFirstMatchedFrequency

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter MeasureTheory
open scoped Topology

noncomputable def basis (ell : ℕ) (b c d Z : ℂ) : ℂ :=
  (((b*Complex.log (exteriorAnalyticRho Z-1)+d)/(exteriorAnalyticRho Z)^(2*ell))*
      lowFrequencyAmplitudeSheetPerturbation ell 0 Z+
    c/(exteriorAnalyticRho Z)^(2*ell)*SpatialForcing.residualFirst ell Z)*
      Forcing.commonZeroRatio ell Z

noncomputable def firstBasis (ell : ℕ) : ℂ→ℂ := basis ell 2 (-1) 0
noncomputable def secondBasis (ell : ℕ) : ℂ→ℂ := basis ell 0 0 (-2)

/-- Exact finite anchor dependence of the actual regular first forcing.
This identity is used to prove the diagonal seed is holomorphic; fixed
anchor analyticity alone would not justify that conclusion. -/
theorem actual_anchor_decomposition (ell : ℕ) (a a0 Z : ℂ) :
    SpatialForcing.regularForcing ell a Z=SpatialForcing.regularForcing ell a0 Z+
      (radialPrimitive (2*ell) a-radialPrimitive (2*ell) a0)*firstBasis ell Z+
      (SpatialForcing.radialLogPrimitive (2*ell) a-
        SpatialForcing.radialLogPrimitive (2*ell) a0)*secondBasis ell Z := by
  simp only [SpatialForcing.regularForcing,SpatialForcing.firstForcing,
    SpatialForcing.firstKernel,SpatialForcing.zeroKernel,
    SpatialForcing.kernelPrimitive,firstBasis,secondBasis,basis]
  ring

theorem actual_basis_analytic (ell : ℕ) (hell : 2≤ell) (b c d : ℂ) :
    AnalyticOnNhd ℂ (basis ell b c d) {Z:ℂ | 0<Z.re} := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hS
  intro Z hZ
  have hi := exterior_analytic_inverse Z (Or.inl hZ)
  have hr := exterior_slit_rho_ne_zero hi.1
  have hρ := (low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ)).differentiableAt
  have hl := ((Complex.hasDerivAt_log hi.1).comp Z
    ((low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ)).sub_const 1)).differentiableAt
  have hF := (differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (1:ℂ)).div hρ hr)
  have hE := (Forcing.actual_common_zero_ratio_analytic ell hell Z hZ).differentiableAt
  have hR0 : DifferentiableAt ℂ (fun W => lowFrequencyAmplitudeSheetPerturbation ell 0 W) Z := by
    have he : (fun W => lowFrequencyAmplitudeSheetPerturbation ell 0 W)=
      (fun W => lowFrequencyAmplitudeF (exteriorAnalyticRho W)/(exteriorAnalyticRho W)^3*
        (3-(ell:ℂ)*((ell:ℂ)+2))) := funext (SpatialForcing.actual_spatial_zero_residual ell)
    rw [he]
    exact ((hF.div (hρ.pow 3) (pow_ne_zero _ hr)).mul_const _)
  have hR1 : DifferentiableAt ℂ (SpatialForcing.residualFirst ell) Z :=
    ((hF.const_mul ((2*ell+1:ℕ):ℂ)).div (hρ.pow 2) (pow_ne_zero _ hr))
  exact (((((hl.const_mul b).add_const d).div (hρ.pow (2*ell)) (pow_ne_zero _ hr)).mul hR0).add
    (((differentiableAt_const c).div (hρ.pow (2*ell)) (pow_ne_zero _ hr)).mul hR1)).mul hE
      |>.differentiableWithinAt


noncomputable def basisPrimitive (ell : ℕ) (b c d : ℂ) : ℂ→ℂ :=
  strengthContourPrimitive (basis ell b c d) 1

theorem actual_basis_primitive_derivative (ell : ℕ) (hell : 2≤ell) (b c d : ℂ)
    {Z : ℂ} (hZ : 0<Z.re) :
    HasDerivAt (basisPrimitive ell b c d) (basis ell b c d Z) Z := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ha := actual_basis_analytic ell hell b c d
  exact strength_contour_construct_primitive hS
    ((convex_halfSpace_re_gt (0:ℝ)).starConvex (by norm_num : (1:ℂ)∈{Z:ℂ | 0<Z.re}))
    (fun W hW => (ha W hW).differentiableAt.hasDerivAt) ha.deriv.continuousOn hZ

end RWZ.LowFrequencyBranchFirst.SeedBasis
