import RWZ.LowFrequencyBranchFirstSpatialFarRadial

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

noncomputable def value (ell : ℕ) (Z : ℂ) : ℂ :=
  radialValue ell (exteriorAnalyticRho Z)

noncomputable def first (ell : ℕ) (Z : ℂ) : ℂ :=
  lowFrequencyAmplitudeF (exteriorAnalyticRho Z)*radialFirst ell (exteriorAnalyticRho Z)

def domain (ell : ℕ) : Set ℂ :=
  {Z | 0 < Z.re ∧ ‖(exteriorAnalyticRho Z)⁻¹‖ < 1/growth ell}

theorem actual_value_hasDeriv (ell : ℕ) (hell : 2 ≤ ell) {Z : ℂ} (hZ : Z ∈ domain ell) :
    HasDerivAt (value ell) (first ell Z) Z := by
  have hρ := low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ.1)
  have hn := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ.1)).1
  convert (actual_radial_value_derivative ell hell hn hZ.2).comp Z hρ using 1
  dsimp [value,first]
  ring

theorem actual_first_hasDeriv (ell : ℕ) (hell : 2 ≤ ell) {Z : ℂ} (hZ : Z ∈ domain ell) :
    HasDerivAt (first ell) (exteriorPotential .axial ell Z*value ell Z) Z := by
  let r := exteriorAnalyticRho Z
  have hρ := low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ.1)
  have hn : r ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ.1)).1
  have hF : HasDerivAt (fun W => lowFrequencyAmplitudeF (exteriorAnalyticRho W))
      (lowFrequencyAmplitudeF r/r^2) Z := by
    convert ((hρ.inv hn).const_sub (1:ℂ)) using 1
    dsimp [lowFrequencyAmplitudeF]
    field_simp [hn]
    ring
  have hd := hF.mul ((actual_radial_first_derivative ell hell hn hZ.2).comp Z hρ)
  have he := actual_radial_zero_ode ell hell hn hZ.2
  have hQ := low_frequency_amplitude_sheet_radial_rw_actual ell Z (Or.inl hZ.1)
  apply hd.congr_deriv
  rw [←hQ]
  change lowFrequencyAmplitudeF r/r^2*radialFirst ell r+
      lowFrequencyAmplitudeF r*(radialSecond ell r*lowFrequencyAmplitudeF r)=
    lowFrequencyAmplitudeRadialRW ((ell:ℂ)*((ell:ℂ)+1)) r*radialValue ell r
  dsimp [lowFrequencyAmplitudeRadialRW,lowFrequencyAmplitudeF]
  linear_combination (1-r⁻¹)*he

theorem actual_value_analytic (ell : ℕ) (hell : 2 ≤ ell) {Z : ℂ} (hZ : Z ∈ domain ell) :
    AnalyticAt ℂ (value ell) Z := by
  have hn := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ.1)).1
  have hr : AnalyticAt ℂ exteriorAnalyticRho Z := by
    have hd : DifferentiableOn ℂ exteriorAnalyticRho {W:ℂ | 0<W.re} :=
      fun W hW => (low_frequency_amplitude_sheet_rho_derivative W (Or.inl hW)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) Z hZ.1
  have hp := actual_profile_analytic ell hell (exteriorAnalyticRho Z)⁻¹ (by
    simpa only [Metric.mem_ball,dist_zero_right] using hZ.2)
  exact (hp.comp (f:=fun W => (exteriorAnalyticRho W)⁻¹) (hr.inv hn)).div (hr.pow ell) (pow_ne_zero _ hn)

end RWZ.LowFrequencyBranchFirst.SpatialFar
