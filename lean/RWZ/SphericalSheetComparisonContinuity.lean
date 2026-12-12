import RWZ.SphericalSheetComparisonRatio

namespace RWZ.SphericalSheetComparison
open Polynomial Complex Real Filter
open scoped Topology

theorem reference_vertical_continuous (ell : ℕ) (ν A σ : ℝ) (hA : 0<A) :
    Continuous (fun t : ℝ => reference ell ν ((A:ℂ)+(σ*t:ℝ)*Complex.I)) := by
  let r : ℝ → ℂ := fun t => exteriorAnalyticRho ((A:ℂ)+(σ*t:ℝ)*Complex.I)
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  have hZ (t : ℝ) : 0<((A:ℂ)+(σ*t:ℝ)*Complex.I).re := by simpa using hA
  have hr : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp (f:=fun t : ℝ => (A:ℂ)+(σ*t:ℝ)*Complex.I)
      (exterior_analytic_rho_holomorphic _ (Or.inl (hZ t))).continuousAt (by fun_prop)
  have hr0 (t : ℝ) : r t ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (hZ t))).1
  have hp : Continuous (fun t : ℝ => P.eval (-(ν:ℂ)*r t)) :=
    P.continuous.comp (continuous_const.mul hr)
  have henv : Continuous (fun t : ℝ => lowFrequencyAmplitudeEnvelope ell (-(ν:ℂ)) (r t)) :=
    hp.div (hr.pow ell) (fun t => pow_ne_zero _ (hr0 t))
  have he : Continuous (fun t : ℝ => Complex.exp ((ν:ℂ)*((A:ℂ)+(σ*t:ℝ)*Complex.I))) := by fun_prop
  exact he.mul henv

theorem actual_reference_nonzero (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ Z : ℂ, Z.re=A → reference ell ν Z ≠ 0 := by
  obtain ⟨c,S,hc,hS,he⟩ := actual_reference_norms ell A hA
  filter_upwards [he,self_mem_nhdsWithin] with ν hν hν0 Z hZA
  have hνpos : 0<ν := hν0
  have hZ : 0<Z.re := hZA.symm ▸ hA
  have hq : 0<‖exteriorAnalyticRho Z‖ := norm_pos_iff.mpr
    (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl hZ)).1)
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (Real.exp_pos _))
    (pow_pos (by positivity) ell)) (hν Z hZA).1

end RWZ.SphericalSheetComparison
