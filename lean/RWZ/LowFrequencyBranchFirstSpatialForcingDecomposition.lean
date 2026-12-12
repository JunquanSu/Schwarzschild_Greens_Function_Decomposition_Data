import RWZ.LowFrequencyBranchFirstSpatialForcingMajorant

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

private theorem regular_algebra (n : ℕ) (r F Q B A J E c : ℂ) (hr : r≠0) :
    (-(2/r^n)*J*(F/r^3*Q)+(B-A)/r^n*(c*F/r^2))*E-F/r=
      E*((-2*Q*F*J)/r^(n+3)+F*(c*(B-A)-r^(n+1))/r^(n+2))+(E-1)*F/r := by
  simp only [pow_add,pow_succ]
  field_simp [hr]
  ring_nf
  simp only [inv_pow]
  field_simp [hr]
  ring

/-- Exact actual regularized first forcing. The first-kernel term and
the residual first jet are both retained. The leading unit logarithm
is removed from the SAME actual E0-weighted field. -/
theorem actual_regular_forcing_decomposition (ell : ℕ) (a : ℂ) {Z : ℂ}
    (hZ : 0<Z.re) :
    regularForcing ell a Z=
      Forcing.commonZeroRatio ell Z*
        ((-2*(3-(ell:ℂ)*((ell:ℂ)+2))*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)*
            kernelPrimitive (2*ell) a (exteriorAnalyticRho Z))/(exteriorAnalyticRho Z)^(2*ell+3)+
          lowFrequencyAmplitudeF (exteriorAnalyticRho Z)*
            (((2*ell+1:ℕ):ℂ)*(radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) a)-
              (exteriorAnalyticRho Z)^(2*ell+1))/(exteriorAnalyticRho Z)^(2*ell+2))+
        (Forcing.commonZeroRatio ell Z-1)*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/exteriorAnalyticRho Z := by
  have hr := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ)).1
  dsimp only [regularForcing,firstForcing]
  rw [actual_spatial_zero_residual]
  exact regular_algebra (2*ell) (exteriorAnalyticRho Z) (lowFrequencyAmplitudeF (exteriorAnalyticRho Z))
    (3-(ell:ℂ)*((ell:ℂ)+2)) (radialPrimitive (2*ell) (exteriorAnalyticRho Z)) (radialPrimitive (2*ell) a)
      (kernelPrimitive (2*ell) a (exteriorAnalyticRho Z)) (Forcing.commonZeroRatio ell Z) ((2*ell+1:ℕ):ℂ) hr

theorem actual_exterior_F_norm {r : ℂ} (hr : 1≤‖r‖) : ‖lowFrequencyAmplitudeF r‖≤2 := by
  have hp : 0<‖r‖ := zero_lt_one.trans_le hr
  calc
    _ ≤ 1+1/‖r‖ := by
      have hh := norm_sub_le (1:ℂ) ((1:ℂ)/r)
      simpa only [lowFrequencyAmplitudeF,norm_div,norm_one] using hh
    _ ≤ 2 := by have hh := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hr);norm_num at hh;simp only [one_div];linarith

private theorem cancel_radius_power (n m : ℕ) (C H R : ℝ) (hR : R≠0) :
    (C*R^n*H)/R^(n+m)=C*H/R^m := by
  rw [pow_add]
  calc
    _ = (R^n*(C*H))/(R^n*R^m) := by ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero _ hR)

theorem actual_kernel_residual_norm_bound (ell : ℕ) (a : ℂ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖(-2*(3-(ell:ℂ)*((ell:ℂ)+2))*lowFrequencyAmplitudeF r*kernelPrimitive (2*ell) a r)/r^(2*ell+3)‖≤
        C*(‖Complex.log (r-1)‖+1)^2/‖r‖^2 := by
  obtain ⟨CJ,hCJ,hJ⟩ := actual_kernel_primitive_log_square_bound (2*ell) a
  let q := (3-(ell:ℂ)*((ell:ℂ)+2))
  let C := 4*(‖q‖+1)*CJ
  refine ⟨C,by dsimp [C];positivity,fun r hr => ?_⟩
  have hR : 0<‖r‖ := by linarith
  have hnum : ‖-2*q*lowFrequencyAmplitudeF r*kernelPrimitive (2*ell) a r‖≤
      4*(‖q‖+1)*CJ*‖r‖^(2*ell+1)*(‖Complex.log (r-1)‖+1)^2 := by
    rw [norm_mul,norm_mul,norm_mul]
    norm_num only [norm_neg,Complex.norm_ofNat]
    calc
      2*‖q‖*‖lowFrequencyAmplitudeF r‖*‖kernelPrimitive (2*ell) a r‖≤
          2*(‖q‖+1)*2*(CJ*‖r‖^(2*ell+1)*(‖Complex.log (r-1)‖+1)^2) := by
        gcongr
        · linarith [norm_nonneg q]
        · exact actual_exterior_F_norm (by linarith)
        · exact hJ r hr
      _ = _ := by ring
  rw [norm_div,norm_pow]
  apply (div_le_div_of_nonneg_right hnum (by positivity : 0≤‖r‖^(2*ell+3))).trans_eq
  change (C*‖r‖^(2*ell+1)*(‖Complex.log (r-1)‖+1)^2)/‖r‖^(2*ell+3)=_
  exact cancel_radius_power (2*ell+1) 2 C _ ‖r‖ hR.ne'

theorem actual_residual_jet_norm_bound (ell : ℕ) (a : ℂ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖lowFrequencyAmplitudeF r*(((2*ell+1:ℕ):ℂ)*(radialPrimitive (2*ell) r-radialPrimitive (2*ell) a)-
          r^(2*ell+1))/r^(2*ell+2)‖≤C*(‖Complex.log (r-1)‖+1)^2/‖r‖^2 := by
  obtain ⟨CB,hCB,hB⟩ := actual_leading_remainder_log_square_bound (2*ell) a
  refine ⟨2*CB,by positivity,fun r hr => ?_⟩
  have hR : 0<‖r‖ := by linarith
  rw [norm_div,norm_mul,norm_pow]
  calc
    _ ≤ (2*(CB*‖r‖^(2*ell)*(‖Complex.log (r-1)‖+1)^2))/‖r‖^(2*ell+2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (actual_exterior_F_norm (by linarith)) (hB r hr) (norm_nonneg _) (by norm_num)) (by positivity)
    _ = (2*CB)*(‖Complex.log (r-1)‖+1)^2/‖r‖^2 := by
      convert cancel_radius_power (2*ell) 2 (2*CB) ((‖Complex.log (r-1)‖+1)^2) ‖r‖ hR.ne' using 1
      ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
