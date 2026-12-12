import RWZ.SphericalSheetSeparationMajorant

namespace RWZ
open Polynomial Complex Real Filter Set MeasureTheory
open scoped Topology

theorem spherical_sheet_weight_integral :
    IntegrableOn (fun t : ℝ => 1/(1+t)^2) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0,1/(1+t)^2)=1 := by
  have hd (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun t : ℝ => -(1+t)⁻¹) (1/(1+t)^2) t := by
    have hn : 1+t ≠ 0 := by have : 0≤t := ht; linarith
    simpa only [zero_add,neg_div,neg_neg,one_div] using
      (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).inv hn).neg
  have hp (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ 1/(1+t)^2 := by positivity
  have hlim : Tendsto (fun t : ℝ => -(1+t)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hlim,?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hlim

theorem spherical_sheet_line_continuous (ell : ℕ) (A ν : ℝ) (hA : 0<A)
    (hd : ∀ Z : ℂ, Z.re=A →
      (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*exteriorAnalyticRho Z) ≠ 0) :
    Continuous (fun t : ℝ => sphericalSheetPerturbation ell ν ((A:ℂ)+(t:ℂ)*Complex.I)) := by
  let r : ℝ → ℂ := fun t => exteriorAnalyticRho ((A:ℂ)+(t:ℂ)*Complex.I)
  let Q := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  apply continuous_iff_continuousAt.mpr
  intro t
  have hZ : 0<((A:ℂ)+(t:ℂ)*Complex.I).re := by simpa using hA
  have hline : ContinuousAt (fun t : ℝ => (A:ℂ)+(t:ℂ)*Complex.I) t := by fun_prop
  have hr : ContinuousAt r t :=
    ContinuousAt.comp (f := fun t : ℝ => (A:ℂ)+(t:ℂ)*Complex.I)
      (exterior_analytic_rho_holomorphic _ (Or.inl hZ)).continuousAt hline
  have hr0 : r t ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl hZ)).1
  have hf : ContinuousAt (fun t => lowFrequencyAmplitudeF (r t)) t :=
    continuousAt_const.sub (continuousAt_const.div hr hr0)
  have hQ : ContinuousAt (fun t => Q.eval (-(ν:ℂ)*r t)) t :=
    Q.continuous.continuousAt.comp (continuousAt_const.mul hr)
  have hP : ContinuousAt (fun t => P.eval (-(ν:ℂ)*r t)) t :=
    P.continuous.continuousAt.comp (continuousAt_const.mul hr)
  exact (hf.div (hr.pow 3) (pow_ne_zero _ hr0)).mul
    (hQ.div hP (hd _ (by simp)))

/-- The ACTUAL RW residual has a frequency-uniform finite first moment
on BOTH genuine vertical rays. The constant comes from the derived actual
polynomial denominator and radial bounds, never a caller L1 premise. -/
theorem spherical_sheet_actual_residual_first_moment (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        IntegrableOn (fun t : ℝ => (1+t)*‖sphericalSheetPerturbation ell ν
          ((A:ℂ)+(σ*t:ℝ)*Complex.I)‖) (Ioi 0) ∧
        (∫ t : ℝ in Ioi 0,(1+t)*‖sphericalSheetPerturbation ell ν
          ((A:ℂ)+(σ*t:ℝ)*Complex.I)‖) ≤ K := by
  obtain ⟨K,hK,he⟩ := spherical_sheet_actual_residual_majorant ell A hA
  obtain ⟨c,hc,hce⟩ := spherical_sheet_actual_polynomial_lower ell A
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hce] with ν hν hνc σ hσ
  have hden (Z : ℂ) (hZA : Z.re=A) :
      (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*exteriorAnalyticRho Z) ≠ 0 := by
    have hZ : 0<Z.re := hZA.symm ▸ hA
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (mul_pos hc (pow_pos (by positivity) _)) (hνc Z (Or.inl hZ) hZA)
  have hcont : Continuous (fun t : ℝ => (1+t)*‖sphericalSheetPerturbation ell ν
      ((A:ℂ)+(σ*t:ℝ)*Complex.I)‖) := by
    exact (continuous_const.add continuous_id).mul
      (((spherical_sheet_line_continuous ell A ν hA hden).comp
        (continuous_const.mul continuous_id)).norm)
  have hwi : IntegrableOn (fun t : ℝ => K/(1+t)^2) (Ioi 0) := by
    simpa only [mul_one_div] using spherical_sheet_weight_integral.1.const_mul K
  have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ‖(1+t)*‖sphericalSheetPerturbation ell ν ((A:ℂ)+(σ*t:ℝ)*Complex.I)‖‖ ≤ K/(1+t)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have hs : |σ*t|=t := by rcases hσ with rfl|rfl <;> simp [abs_of_pos ht0]
    have hm := hν ((A:ℂ)+(σ*t:ℝ)*Complex.I) (by simp)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,zero_mul,add_zero,zero_add] at hm
    rw [hs] at hm
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by linarith : 0<1+t),
      abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ (1+t)*(K/(1+t)^3) := mul_le_mul_of_nonneg_left hm (by linarith)
      _ = _ := by field_simp [show 1+t ≠ 0 by linarith]; ring
  have hi := hwi.mono' hcont.aestronglyMeasurable.restrict hb
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t : ℝ in Ioi 0,K/(1+t)^2 :=
      integral_mono_ae hi hwi (hb.mono (fun t ht => (le_abs_self _).trans ht))
    _ = K := by
      simp only [←mul_one_div K ((1+_)^2),integral_const_mul,
        spherical_sheet_weight_integral.2,mul_one]

end RWZ
