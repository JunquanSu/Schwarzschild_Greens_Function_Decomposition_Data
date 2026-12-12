import RWZ.LowFrequencyBranchFirstSeedPrimitive

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

theorem radial_log_linear_bound {r : ℂ} (hr : 2≤‖r‖) :
    ‖Complex.log (r-1)‖≤(1+Real.pi)*‖r‖ := by
  have hlow : 1≤‖r-1‖ := by
    have h := norm_sub_norm_le r (1:ℂ)
    norm_num only [norm_one] at h
    linarith
  have hhi : ‖r-1‖≤‖r‖+1 := by simpa only [norm_one] using norm_sub_le r (1:ℂ)
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0<‖r-1‖)
  have hg := exterior_inverse_log_norm hlow
  nlinarith [Real.pi_pos]

theorem actual_profile_uniform_far_bound (ell : ℕ) (hell : 2≤ell) :
    ∃ R E : ℝ,0<R ∧ 0<E ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      2≤‖exteriorAnalyticRho Z‖ ∧ ‖Forcing.commonZeroRatio ell Z‖≤E := by
  obtain ⟨RE,CE,hRE,hCE,hE⟩ := SpatialFar.actual_common_profile_uniform_spatial_far ell hell
  obtain ⟨RG,_hRG,hgeom⟩ := SpatialFar.actual_spatial_far_threshold ell
  refine ⟨max (max RE RG) 8,CE+1,lt_of_lt_of_le hRE
    ((le_max_left _ _).trans (le_max_left _ _)),by positivity,fun Z hZ hnorm => ?_⟩
  have hREZ := (le_max_left RE RG).trans ((le_max_left _ _).trans hnorm)
  have hRGZ := (le_max_right RE RG).trans ((le_max_left _ _).trans hnorm)
  have hg := (hgeom Z hZ hRGZ).2
  have hr : 2≤‖exteriorAnalyticRho Z‖ := by
    have h8 := (le_max_right (max RE RG) 8).trans hnorm
    linarith
  refine ⟨hr,?_⟩
  have hh := hE Z hZ hREZ
  have hn := norm_sub_norm_le (Forcing.commonZeroRatio ell Z) (1:ℂ)
  norm_num only [norm_one] at hn
  have hdiv : CE/‖exteriorAnalyticRho Z‖≤CE := by
    apply (div_le_iff₀ (by linarith : 0<‖exteriorAnalyticRho Z‖)).mpr
    nlinarith
  linarith

private theorem radial_algebra (x N u v k m e : ℝ) (hx : x≠0) (hN : N≠0) :
    ((u*x/N)*(v/x^3)+(k/N)*(2*m/x^2))*e=
      ((u*v+2*k*m)*e)/(N*x^2) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [hx,hN]
  ring

theorem actual_basis_uniform_radial_bound (ell : ℕ) (hell : 2≤ell) (b c d : ℂ) :
    ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖basis ell b c d Z‖≤D/‖exteriorAnalyticRho Z‖^(2*ell+2) := by
  obtain ⟨R,E,hR,hE,hfar⟩ := actual_profile_uniform_far_bound ell hell
  let q := ‖3-(ell:ℂ)*((ell:ℂ)+2)‖
  let m := ‖((2*ell+1:ℕ):ℂ)‖
  let u := ‖b‖*(1+Real.pi)+‖d‖
  let D := (u*(2*q)+2*‖c‖*m)*E+1
  refine ⟨R,D,hR,by dsimp [D,u];positivity,fun Z hZ hnorm => ?_⟩
  obtain ⟨hr,hEz⟩ := hfar Z hZ hnorm
  let r := exteriorAnalyticRho Z
  let x := ‖r‖
  have hx : 0<x := by dsimp [x,r];linarith
  have hF := SpatialForcing.actual_exterior_F_norm (r:=r) (by linarith : 1≤‖r‖)
  have hR0 : ‖lowFrequencyAmplitudeSheetPerturbation ell 0 Z‖≤2*q/x^3 := by
    rw [SpatialForcing.actual_spatial_zero_residual,norm_mul,norm_div,norm_pow]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hF (by positivity)) (norm_nonneg _)).trans_eq (by dsimp [q,x,r];ring)
  have hR1 : ‖SpatialForcing.residualFirst ell Z‖≤2*m/x^2 := by
    rw [SpatialForcing.residualFirst,norm_div,norm_mul,norm_pow]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (norm_nonneg _)) (by positivity)).trans_eq (by dsimp [m,x,r];ring)
  have hnum : ‖b*Complex.log (r-1)+d‖≤u*x := by
    calc
      _ ≤ ‖b‖*‖Complex.log (r-1)‖+‖d‖ := by simpa only [norm_mul] using norm_add_le (b*Complex.log (r-1)) d
      _ ≤ ‖b‖*((1+Real.pi)*x)+‖d‖ := add_le_add_right (mul_le_mul_of_nonneg_left
        (radial_log_linear_bound hr) (norm_nonneg _)) _
      _ ≤ u*x := by dsimp [u];nlinarith [norm_nonneg d]
  rw [basis,norm_mul]
  calc
    _ ≤ ((u*x/x^(2*ell))*(2*q/x^3)+(‖c‖/x^(2*ell))*(2*m/x^2))*E := by
      apply mul_le_mul _ hEz (norm_nonneg _) (by dsimp [u,q,m];positivity)
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,norm_div,norm_div,norm_pow]
      exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hR0
        (norm_nonneg _) (by dsimp [u];positivity))
        (mul_le_mul_of_nonneg_left hR1 (by positivity))
    _ = ((u*(2*q)+2*‖c‖*m)*E)/x^(2*ell+2) := by
      rw [radial_algebra x (x^(2*ell)) u (2*q) ‖c‖ m E hx.ne' (pow_ne_zero _ hx.ne'),pow_add]
    _ ≤ D/x^(2*ell+2) := div_le_div_of_nonneg_right (by dsimp [D];linarith) (by positivity)

theorem actual_second_basis_radial_bound (ell : ℕ) (hell : 2≤ell) (d : ℂ) :
    ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖basis ell 0 0 d Z‖≤D/‖exteriorAnalyticRho Z‖^(2*ell+3) := by
  obtain ⟨R,E,hR,hE,hfar⟩ := actual_profile_uniform_far_bound ell hell
  let q := ‖3-(ell:ℂ)*((ell:ℂ)+2)‖
  refine ⟨R,‖d‖*(2*q)*E+1,hR,by dsimp [q];positivity,fun Z hZ hnorm => ?_⟩
  obtain ⟨hr,hEz⟩ := hfar Z hZ hnorm
  let r := exteriorAnalyticRho Z
  have hF := SpatialForcing.actual_exterior_F_norm (r:=r) (by linarith : 1≤‖r‖)
  have hR0 : ‖lowFrequencyAmplitudeSheetPerturbation ell 0 Z‖≤2*q/‖r‖^3 := by
    rw [SpatialForcing.actual_spatial_zero_residual,norm_mul,norm_div,norm_pow]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hF (by positivity)) (norm_nonneg _)).trans_eq (by dsimp [q,r];ring)
  simp only [basis,zero_mul,zero_div,zero_add,mul_zero,add_zero,norm_mul,norm_div,norm_pow]
  calc
    _ ≤ (‖d‖/‖r‖^(2*ell))*(2*q/‖r‖^3)*E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR0 (by positivity)) hEz (norm_nonneg _) (by dsimp [q];positivity)
    _ = (‖d‖*(2*q)*E)/‖r‖^(2*ell+3) := by
      simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (‖d‖*(2*q)*E+1)/‖r‖^(2*ell+3) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)

end RWZ.LowFrequencyBranchFirst.SeedBasis
