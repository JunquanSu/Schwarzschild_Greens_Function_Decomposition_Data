import RWZ.SphericalSheetSeparation

namespace RWZ.SphericalSheetComparison
open Polynomial Complex Real Filter Finset
open scoped Topology

/-- The actual explicit comparison reference at NIA s=-nu. The same
rho/Log branch is retained in the exponential phase and rational envelope.
It is not defined as the selected Jost solution. -/
noncomputable def reference (ell : ℕ) (ν : ℝ) (Z : ℂ) : ℂ :=
  Complex.exp ((ν:ℂ)*Z)*lowFrequencyAmplitudeEnvelope ell (-(ν:ℂ)) (exteriorAnalyticRho Z)

theorem reference_norm (ell : ℕ) (ν : ℝ) (Z : ℂ) :
    ‖reference ell ν Z‖ = Real.exp (ν*Z.re)*
      ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*exteriorAnalyticRho Z)‖/
      ‖exteriorAnalyticRho Z‖^ell := by
  simp [reference,lowFrequencyAmplitudeEnvelope,norm_mul,norm_div,norm_pow,
    Complex.norm_exp,Complex.mul_re,mul_div_assoc]

private theorem radial_power (ν q : ℝ) (hq : q ≠ 0) (ell : ℕ) :
    (ν+1/q)^ell=(1+ν*q)^ell/q^ell := by
  rw [←div_pow]
  congr 1
  field_simp [hq]
  ring

/-- Actual upper/lower reference norms, uniform on the whole fixed-Re
line and for small positive nu, derived from the actual polynomial bound. -/
theorem actual_reference_norms (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ c S : ℝ, 0<c ∧ 0<S ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ Z : ℂ, Z.re=A →
        c*Real.exp (ν*A)*(ν+1/‖exteriorAnalyticRho Z‖)^ell ≤ ‖reference ell ν Z‖ ∧
        ‖reference ell ν Z‖ ≤ S*Real.exp (ν*A)*(ν+1/‖exteriorAnalyticRho Z‖)^ell := by
  classical
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  let T : ℝ := ∑ j ∈ range (ell+1),‖P.coeff j‖
  have hT : 0≤T := Finset.sum_nonneg (fun j hj => norm_nonneg _)
  have hdeg : P.natDegree ≤ ell := by
    simp only [P,lowFrequencyAmplitudeComplexPolynomial,Polynomial.natDegree_map,
      low_frequency_amplitude_polynomial_degree,le_refl]
  obtain ⟨c,hc,he⟩ := spherical_sheet_actual_polynomial_lower ell A
  refine ⟨c,T+1,hc,by linarith,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with ν hν hν0 Z hZA
  have hνpos : 0<ν := hν0
  have hZ : 0<Z.re := hZA.symm ▸ hA
  let q := ‖exteriorAnalyticRho Z‖
  have hq : 0<q := norm_pos_iff.mpr
    (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ)).1)
  have hn : ‖-(ν:ℂ)*exteriorAnalyticRho Z‖=ν*q := by
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνpos,q]
  have hl := hν Z (Or.inl hZ) hZA
  rw [hn] at hl
  have hu := spherical_sheet_polynomial_upper P ell hdeg (-(ν:ℂ)*exteriorAnalyticRho Z)
  rw [hn] at hu
  have hu' : ‖P.eval (-(ν:ℂ)*exteriorAnalyticRho Z)‖ ≤ (T+1)*(1+ν*q)^ell := by
    apply hu.trans
    dsimp [T] at hT ⊢
    nlinarith [pow_nonneg (show 0≤1+ν*q by positivity) ell]
  rw [reference_norm,hZA]
  change c*Real.exp (ν*A)*(ν+1/q)^ell ≤ _ ∧ _ ≤ (T+1)*Real.exp (ν*A)*(ν+1/q)^ell
  rw [radial_power ν q hq.ne' ell]
  constructor
  · have hd := div_le_div_of_nonneg_right hl (pow_pos hq ell).le
    have hh := mul_le_mul_of_nonneg_left hd (Real.exp_pos (ν*A)).le
    convert hh using 1 <;> ring
  · have hd := div_le_div_of_nonneg_right hu' (pow_pos hq ell).le
    have hh := mul_le_mul_of_nonneg_left hd (Real.exp_pos (ν*A)).le
    convert hh using 1 <;> ring

end RWZ.SphericalSheetComparison
