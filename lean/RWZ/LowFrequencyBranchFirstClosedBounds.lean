import RWZ.LowFrequencyBranchFirstClosedFinite

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost Polynomial
open scoped Topology

theorem polynomial_exterior_power_bound (P : ℂ[X]) (n : ℕ) (hn : P.natDegree ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 ≤ ‖w‖ → ‖P.eval w‖ ≤ C*‖w‖^n := by
  let C := (∑ j ∈ Finset.range (n+1),‖P.coeff j‖)+1
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro w hw
  calc
    _ = ‖∑ j ∈ Finset.range (n+1),P.coeff j*w^j‖ := congrArg norm (eval_eq_sum_range' (by omega : P.natDegree < n+1) w)
    _ ≤ ∑ j ∈ Finset.range (n+1),‖P.coeff j*w^j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (n+1),‖P.coeff j‖*‖w‖^j := by simp only [norm_mul,norm_pow]
    _ ≤ ∑ j ∈ Finset.range (n+1),‖P.coeff j‖*‖w‖^n := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by
        have hh := Finset.mem_range.mp hj
        omega)) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (n+1),‖P.coeff j‖)*‖w‖^n := (Finset.sum_mul _ _ _).symm
    _ ≤ C*‖w‖^n := mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (by positivity)

/-- Actual CLOSED free forcing has uniform inverse-cube decay on the
entire closed RHP exterior. No sector-dependent normalization or fit. -/
theorem actual_closed_forcing_exterior_bound (ell : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 0 ≤ w.re → 1 ≤ ‖w‖ →
      ‖SphericalVolterraPrimitive.forcing ell w‖ ≤ C/‖w‖^3 := by
  have hP : (SphericalVolterraPrimitive.P ell).natDegree ≤ ell := by
    dsimp [SphericalVolterraPrimitive.P,lowFrequencyAmplitudeComplexPolynomial]
    exact Polynomial.natDegree_map_le.trans (le_of_eq (low_frequency_amplitude_polynomial_degree ell))
  have hQ : (SphericalVolterraPrimitive.Q ell).natDegree ≤ ell := by
    dsimp [SphericalVolterraPrimitive.Q]
    exact Polynomial.natDegree_map_le.trans (low_frequency_amplitude_residual_degree ell)
  obtain ⟨CP,hCP,hPb⟩ := polynomial_exterior_power_bound (SphericalVolterraPrimitive.P ell) ell hP
  obtain ⟨CQ,hCQ,hQb⟩ := polynomial_exterior_power_bound (SphericalVolterraPrimitive.Q ell) ell hQ
  refine ⟨CP*CQ,by positivity,?_⟩
  intro w hre hw
  have hwn : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw
  have he : ‖Complex.exp (-2*w)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hh : (-2*w).re=(-2:ℝ)*w.re := by norm_num [Complex.mul_re]
    rw [hh]
    linarith
  have hpneg : ‖(SphericalVolterraPrimitive.P ell).eval (-w)‖ ≤ CP*‖w‖^ell := by
    simpa only [norm_neg] using hPb (-w) (by simpa only [norm_neg] using hw)
  have hnum : ‖(SphericalVolterraPrimitive.P ell).eval (-w)-
      Complex.exp (-2*w)*(SphericalVolterraPrimitive.P ell).eval w‖ ≤ 2*CP*‖w‖^ell := by
    calc
      _ ≤ ‖(SphericalVolterraPrimitive.P ell).eval (-w)‖+
          ‖Complex.exp (-2*w)*(SphericalVolterraPrimitive.P ell).eval w‖ := norm_sub_le _ _
      _ ≤ CP*‖w‖^ell+1*(CP*‖w‖^ell) := by
        rw [norm_mul]
        exact add_le_add hpneg (mul_le_mul he (hPb w hw) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hCnorm : ‖SphericalVolterraPrimitive.C ell‖=2 := by simp [SphericalVolterraPrimitive.C,norm_mul]
  unfold SphericalVolterraPrimitive.forcing
  rw [norm_div,norm_mul,norm_mul,norm_pow,hCnorm]
  calc
    _ ≤ ((2*CP*‖w‖^ell)*(CQ*‖w‖^ell))/(2*‖w‖^(2*ell+3)) := div_le_div_of_nonneg_right
      (mul_le_mul hnum (hQb w hw) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      rw [show 2*ell+3=ell+ell+3 by omega,pow_add,pow_add]
      field_simp [hwn.ne']
      ring

end RWZ.LowFrequencyBranchFirst.FreePath
