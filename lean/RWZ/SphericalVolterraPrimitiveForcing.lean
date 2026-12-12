import RWZ.SphericalVolterraPrimitiveJet

namespace RWZ.SphericalVolterraPrimitive
open Polynomial Complex Set Filter
open scoped Topology

noncomputable def Q (ell : ℕ) : ℂ[X] :=
  (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
noncomputable def forcing (ell : ℕ) (w : ℂ) : ℂ :=
  ((P ell).eval (-w)-Complex.exp (-2*w)*(P ell).eval w)*(Q ell).eval w/
    (C ell*w^(2*ell+3))
noncomputable def forcingUnit (ell : ℕ) (w : ℂ) : ℂ :=
  kernelUnit ell w*lowFrequencyAmplitudeResidualRatio ell w
noncomputable def forcingRemainder (ell : ℕ) : ℂ→ℂ :=
  dslope (dslope (forcingUnit ell) 0) 0

theorem residual_ratio_zero (ell : ℕ) :
    lowFrequencyAmplitudeResidualRatio ell 0=3-(ell:ℂ)*((ell:ℂ)+2) := by
  have hQ : (Q ell).eval 0=(3-(ell:ℂ)*((ell:ℂ)+2))*lowFrequencyActualUPConstant ell := by
    simp only [Q,←coeff_zero_eq_eval_zero,coeff_map,low_frequency_amplitude_residual_coeff,
      Nat.cast_zero,sub_zero]
    rw [coeff_zero_eq_eval_zero,low_frequency_amplitude_polynomial_zero]
    push_cast
    rfl
  change (Q ell).eval 0/(P ell).eval 0=_
  rw [hQ]
  have hP : lowFrequencyActualUPConstant ell=(P ell).eval 0 :=
    (low_frequency_amplitude_complex_zero ell).symm
  rw [hP,mul_div_cancel_right₀ _ (polynomial_zero_nonzero ell)]

theorem residual_ratio_analytic (ell : ℕ) :
    AnalyticAt ℂ (lowFrequencyAmplitudeResidualRatio ell) 0 :=
  ((Q ell).differentiable.analyticAt 0).div ((P ell).differentiable.analyticAt 0)
    (polynomial_zero_nonzero ell)

theorem forcing_unit_analytic (ell : ℕ) (hell : 1≤ell) : AnalyticAt ℂ (forcingUnit ell) 0 :=
  (kernel_unit_analytic ell hell).mul (residual_ratio_analytic ell)

theorem forcing_unit_jet (ell : ℕ) (hell : 1≤ell) :
    forcingUnit ell 0=(3-(ell:ℂ)*((ell:ℂ)+2))/((2*ell+1:ℕ):ℂ) ∧
      deriv (forcingUnit ell) 0=1 := by
  obtain ⟨h0,h1⟩ := kernel_unit_jet ell hell
  have hd := (kernel_unit_analytic ell hell).differentiableAt.hasDerivAt.mul
    (low_frequency_amplitude_residual_ratio_derivative_zero ell hell)
  have hn : 2*(ell:ℂ)+1≠0 := by exact_mod_cast (by omega : 2*ell+1≠0)
  constructor
  · simp only [forcingUnit,h0,residual_ratio_zero,one_div,mul_comm]
    rfl
  · simpa [forcingUnit,h1,h0,hn] using hd.deriv

theorem forcing_remainder_analytic (ell : ℕ) (hell : 1≤ell) :
    AnalyticAt ℂ (forcingRemainder ell) 0 :=
  analytic_dslope_zero (analytic_dslope_zero (forcing_unit_analytic ell hell))

theorem forcing_eq_unit (ell : ℕ) {w : ℂ} (hw : w≠0) (hp : (P ell).eval w≠0) :
    forcing ell w=forcingUnit ell w/w^2 := by
  have hk := kernel_factor ell w
  rw [kernel_off_zero ell hw] at hk
  have he : forcing ell w=rawKernel ell w*lowFrequencyAmplitudeResidualRatio ell w/w^3 := by
    change ((P ell).eval (-w)-Complex.exp (-2*w)*(P ell).eval w)*(Q ell).eval w/
      (C ell*w^(2*ell+3))=
      (((P ell).eval w*(P ell).eval (-w)-Complex.exp (-2*w)*((P ell).eval w)^2)/
        (C ell*w^(2*ell)))*((Q ell).eval w/(P ell).eval w)/w^3
    rw [pow_add]
    field_simp [hw,hp,constant_nonzero ell,pow_ne_zero (2*ell) hw]
    ring
  rw [he,hk]
  dsimp [forcingUnit]
  field_simp [hw]
  ring

/-- The closed numerator has no P-denominator. Its exact Laurent principal
part follows from the actual frozen residual jet and the proved free K jet. -/
theorem forcing_principal_part (ell : ℕ) (hell : 1≤ell) :
    forcing ell=ᶠ[𝓝[≠] (0:ℂ)] fun w =>
      ((3-(ell:ℂ)*((ell:ℂ)+2))/((2*ell+1:ℕ):ℂ))/w^2+1/w+forcingRemainder ell w := by
  have hp := ((P ell).continuous.continuousAt).eventually_ne (polynomial_zero_nonzero ell)
  obtain ⟨h0,h1⟩ := forcing_unit_jet ell hell
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hpw hw
  change w≠0 at hw
  have hs := sub_smul_dslope (dslope (forcingUnit ell) 0) 0 w
  have h := sub_smul_dslope (forcingUnit ell) 0 w
  rw [sub_zero,smul_eq_mul,dslope_same,h1] at hs
  rw [sub_zero,smul_eq_mul,h0] at h
  rw [forcing_eq_unit ell hw hpw]
  dsimp [forcingRemainder]
  have hU : forcingUnit ell w=
      (3-(ell:ℂ)*((ell:ℂ)+2))/((2*ell+1:ℕ):ℂ)+w+w^2*dslope (dslope (forcingUnit ell) 0) 0 w := by
    linear_combination -h-w*hs
  rw [hU]
  have hn : 2*(ell:ℂ)+1≠0 := by exact_mod_cast (by omega : 2*ell+1≠0)
  field_simp [hw,hn]
  ring

end RWZ.SphericalVolterraPrimitive
