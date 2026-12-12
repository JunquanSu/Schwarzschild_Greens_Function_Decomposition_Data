import RWZ.LowFrequencyBranchFirstSpatialForcingState

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

theorem actual_spatial_zero_residual (ell : ℕ) (Z : ℂ) :
    lowFrequencyAmplitudeSheetPerturbation ell 0 Z=
      lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^3*
        (3-(ell:ℂ)*((ell:ℂ)+2)) := by
  simp only [lowFrequencyAmplitudeSheetPerturbation,zero_mul,
    SphericalVolterraPrimitive.residual_ratio_zero]

/-- The exact finite first-forcing restrictions extend to ONE actual
holomorphic spatial field on RHP. No desired primitive, first-frequency
limit or contour equality is supplied as a premise. -/
theorem actual_first_forcing_analytic (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    AnalyticOnNhd ℂ (firstForcing ell a) {Z:ℂ | 0<Z.re} := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hS
  intro Z hZ
  have hDom : Z∈exteriorAnalyticDomain := Or.inl hZ
  have hi := exterior_analytic_inverse Z hDom
  have hr := exterior_slit_rho_ne_zero hi.1
  have hρ := (low_frequency_amplitude_sheet_rho_derivative Z hDom).differentiableAt
  have hB := ((radial_primitive_derivative (2*ell) hi.1).comp Z
    (low_frequency_amplitude_sheet_rho_derivative Z hDom)).differentiableAt
  have hJ := (actual_kernel_primitive_spatial_derivative ell a hDom).differentiableAt
  have hK : DifferentiableAt ℂ (firstKernel ell a) Z := by
    exact (((differentiableAt_const (2:ℂ)).div (hρ.pow (2*ell)) (pow_ne_zero _ hr)).neg).mul hJ
  have hK0 : DifferentiableAt ℂ (zeroKernel ell a) Z :=
    (hB.sub_const (radialPrimitive (2*ell) a)).div (hρ.pow (2*ell)) (pow_ne_zero _ hr)
  have hF : DifferentiableAt ℂ (fun W => lowFrequencyAmplitudeF (exteriorAnalyticRho W)) Z :=
    (differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (1:ℂ)).div hρ hr)
  have hR0 : DifferentiableAt ℂ (fun W => lowFrequencyAmplitudeSheetPerturbation ell 0 W) Z := by
    have he : (fun W => lowFrequencyAmplitudeSheetPerturbation ell 0 W)=
        (fun W => lowFrequencyAmplitudeF (exteriorAnalyticRho W)/(exteriorAnalyticRho W)^3*
          (3-(ell:ℂ)*((ell:ℂ)+2))) := funext (actual_spatial_zero_residual ell)
    rw [he]
    exact ((hF.div (hρ.pow 3) (pow_ne_zero _ hr)).mul_const _)
  have hR1 : DifferentiableAt ℂ (residualFirst ell) Z :=
    ((hF.const_mul ((2*ell+1:ℕ):ℂ)).div (hρ.pow 2) (pow_ne_zero _ hr))
  have hE := (Forcing.actual_common_zero_ratio_analytic ell hell Z hZ).differentiableAt
  exact (((hK.mul hR0).add (hK0.mul hR1)).mul hE).differentiableWithinAt

noncomputable def regularForcing (ell : ℕ) (a Z : ℂ) : ℂ :=
  firstForcing ell a Z-lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/exteriorAnalyticRho Z

theorem actual_regular_forcing_analytic (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    AnalyticOnNhd ℂ (regularForcing ell a) {Z:ℂ | 0<Z.re} := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ (fun Z => lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/exteriorAnalyticRho Z)
      {Z:ℂ | 0<Z.re} := by
    intro Z hZ
    have hr := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ)).1
    have hρ := (low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ)).differentiableAt
    exact (((differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (1:ℂ)).div hρ hr)).div hρ hr).differentiableWithinAt
  exact (actual_first_forcing_analytic ell hell a).sub (hD.analyticOnNhd hS)

/-- A genuine constructed common primitive of the regularized actual
first forcing. Existence is proved, not inserted as a contour premise. -/
noncomputable def regularForcingPrimitive (ell : ℕ) (a Z : ℂ) : ℂ :=
  strengthContourPrimitive (regularForcing ell a) 1 Z

theorem actual_regular_forcing_primitive_derivative (ell : ℕ) (hell : 2≤ell) (a : ℂ)
    {Z : ℂ} (hZ : 0<Z.re) :
    HasDerivAt (regularForcingPrimitive ell a) (regularForcing ell a Z) Z := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ha := actual_regular_forcing_analytic ell hell a
  exact strength_contour_construct_primitive hS
    ((convex_halfSpace_re_gt (0:ℝ)).starConvex (by norm_num : (1:ℂ)∈{Z:ℂ | 0<Z.re}))
    (fun W hW => (ha W hW).differentiableAt.hasDerivAt) ha.deriv.continuousOn hZ

end RWZ.LowFrequencyBranchFirst.SpatialForcing
