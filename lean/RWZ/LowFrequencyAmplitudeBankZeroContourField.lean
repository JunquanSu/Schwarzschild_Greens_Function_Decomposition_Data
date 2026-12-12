import RWZ.LowFrequencyAmplitudeBankZeroResponse
import RWZ.SpecialFrequencyStrengthContourPrimitive

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- One spatial density built from actual static solutions; the seed
is a functional input and no frequency asymptotic is asserted here. -/
noncomputable def lowFrequencyAmplitudeZeroContourDensity (ell : ℕ) (a : ℂ)
    (g : ℂ → ℂ) (Z : ℂ) : ℂ :=
  lowFrequencyAmplitudeZeroResponseGreen ell a Z*
    lowFrequencyAmplitudeSheetPerturbation ell 0 Z*
      lowFrequencyAmplitudeZeroResponseM ell Z*g Z

theorem low_frequency_amplitude_zero_contour_density_analytic (ell : ℕ) (hell : 2≤ell)
    (a : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re}) :
    AnalyticOnNhd ℂ (lowFrequencyAmplitudeZeroContourDensity ell a g) {Z:ℂ | 0<Z.re} := by
  have hS : IsOpen {Z:ℂ | 0<Z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hR : DifferentiableOn ℂ (lowFrequencyAmplitudeSheetPerturbation ell 0) {Z:ℂ | 0<Z.re} := by
    intro Z hZ
    have hr := StaticHorizonComplex.rho_nonzero (Or.inl hZ)
    have hd := (low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ)).differentiableAt
    have he := (((differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (1:ℂ)).div hd hr)).div
      (hd.pow 3) (pow_ne_zero _ hr)).mul_const (lowFrequencyAmplitudeResidualRatio ell 0)
    convert he.differentiableWithinAt using 1
    funext W
    simp only [lowFrequencyAmplitudeSheetPerturbation,zero_mul,lowFrequencyAmplitudeF]
  have hM : DifferentiableOn ℂ (lowFrequencyAmplitudeZeroResponseM ell) {Z:ℂ | 0<Z.re} := by
    intro Z hZ
    exact (low_frequency_amplitude_zero_response_M_rows ell hZ).1.differentiableAt.differentiableWithinAt
  have hG : DifferentiableOn ℂ (lowFrequencyAmplitudeZeroResponseGreen ell a) {Z:ℂ | 0<Z.re} := by
    intro Z hZ
    exact (low_frequency_amplitude_zero_response_green_second_deriv ell hell a hZ).differentiableAt.differentiableWithinAt
  exact (((hG.analyticOnNhd hS).mul (hR.analyticOnNhd hS)).mul (hM.analyticOnNhd hS)).mul hg

noncomputable def lowFrequencyAmplitudeZeroContourPrimitive (ell : ℕ) (a : ℂ)
    (g : ℂ → ℂ) (Z : ℂ) : ℂ :=
  strengthContourPrimitive (lowFrequencyAmplitudeZeroContourDensity ell a g) 1 Z

theorem low_frequency_amplitude_zero_contour_primitive_derivative (ell : ℕ) (hell : 2≤ell)
    (a : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    {Z : ℂ} (hZ : 0<Z.re) :
    HasDerivAt (lowFrequencyAmplitudeZeroContourPrimitive ell a g)
      (lowFrequencyAmplitudeZeroContourDensity ell a g Z) Z := by
  have ha := low_frequency_amplitude_zero_contour_density_analytic ell hell a hg
  exact strength_contour_construct_primitive
    (isOpen_lt continuous_const Complex.continuous_re)
    ((convex_halfSpace_re_gt (0:ℝ)).starConvex (by norm_num : (1:ℂ)∈{Z:ℂ | 0<Z.re}))
    (fun W hW => (ha W hW).differentiableAt.hasDerivAt) ha.deriv.continuousOn hZ

end RWZ
