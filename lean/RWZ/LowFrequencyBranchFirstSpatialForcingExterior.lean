import RWZ.LowFrequencyBranchFirstSpatialForcingDecomposition

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

/-- Uniform bound for the SAME actual spatial first forcing after
removing its unit logarithmic derivative. Every state, kernel and
exterior error bound is derived; no desired first-frequency remainder
or arbitrary state normalization is a caller premise. -/
theorem actual_regular_forcing_spatial_exterior_bound (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖regularForcing ell a Z‖≤C*(‖Complex.log (exteriorAnalyticRho Z-1)‖+1)^2/
        ‖exteriorAnalyticRho Z‖^2 := by
  obtain ⟨RE,CE,hRE,hCE,hE⟩ := SpatialFar.actual_common_profile_uniform_spatial_far ell hell
  obtain ⟨RG,hRG,hgeom⟩ := SpatialFar.actual_spatial_far_threshold ell
  obtain ⟨C1,hC1,hfirst⟩ := actual_kernel_residual_norm_bound ell a
  obtain ⟨C2,hC2,hsecond⟩ := actual_residual_jet_norm_bound ell a
  let R := max (max RE RG) 8
  let C := (CE+1)*(C1+C2)+2*CE
  have hR : 0<R := hRE.trans_le ((le_max_left RE RG).trans (le_max_left _ _))
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨R,C,hR,hC,fun Z hZ hnorm => ?_⟩
  let r := exteriorAnalyticRho Z
  let E := Forcing.commonZeroRatio ell Z
  let H := (‖Complex.log (r-1)‖+1)^2
  have hre : RE≤‖Z‖ := (le_max_left RE RG).trans ((le_max_left _ _).trans hnorm)
  have hrg : RG≤‖Z‖ := (le_max_right RE RG).trans ((le_max_left _ _).trans hnorm)
  have hlow := (hgeom Z hZ hrg).2
  have hr2 : 2≤‖r‖ := by
    have hh := (le_max_right (max RE RG) 8).trans hnorm
    change 3*‖Z‖/4≤‖r‖ at hlow
    linarith
  have hrp : 0<‖r‖ := by linarith
  have he : ‖E-1‖≤CE/‖r‖ := hE Z hZ hre
  have hEbound : ‖E‖≤CE+1 := by
    have hh : CE/‖r‖≤CE := by
      apply (div_le_iff₀ hrp).mpr
      nlinarith
    have hb : ‖E‖≤‖E-1‖+1 := by simpa only [sub_add_cancel,norm_one] using norm_add_le (E-1) (1:ℂ)
    linarith
  have hH : 1≤H := by dsimp [H];nlinarith [norm_nonneg (Complex.log (r-1))]
  have hthird : ‖(E-1)*lowFrequencyAmplitudeF r/r‖≤(2*CE)*H/‖r‖^2 := by
    rw [norm_div,norm_mul]
    calc
      _ ≤ ((CE/‖r‖)*2)/‖r‖ := div_le_div_of_nonneg_right
        (mul_le_mul he (actual_exterior_F_norm (by linarith)) (norm_nonneg _) (by positivity)) hrp.le
      _ = (2*CE)/‖r‖^2 := by ring
      _ ≤ (2*CE)*H/‖r‖^2 := div_le_div_of_nonneg_right
        (by nlinarith) (sq_nonneg _)
  rw [actual_regular_forcing_decomposition ell a hZ]
  change ‖E*(_+_)+(E-1)*lowFrequencyAmplitudeF r/r‖≤_
  calc
    _ ≤ ‖E*(_+_)‖+‖(E-1)*lowFrequencyAmplitudeF r/r‖ := norm_add_le _ _
    _ ≤ (CE+1)*(C1*H/‖r‖^2+C2*H/‖r‖^2)+(2*CE)*H/‖r‖^2 := by
      apply add_le_add _ hthird
      rw [norm_mul]
      apply mul_le_mul hEbound _ (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add (hfirst r hr2) (hsecond r hr2))
    _ = C*H/‖r‖^2 := by dsimp [C];ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
