import RWZ.BesselBoundsComplexAnalytic
import Mathlib.Analysis.Complex.Convex

/-! Exact identification of the whole-slit scaled integral by the actual
positive-real rescaling plus the analytic identity theorem. -/
namespace RWZ
open Complex Filter MeasureTheory Set Metric
open scoped Topology

noncomputable def besselBoundsScaledK (z : ℂ) : ℂ :=
  Complex.exp z * besselK1CanonicalState z

theorem bessel_bounds_scaled_K_analytic :
    AnalyticOnNhd ℂ besselBoundsScaledK Complex.slitPlane := by
  intro z hz
  exact analyticAt_cexp.mul (bessel_bounds_state_analytic true z hz)

theorem bessel_bounds_complex_integral_ofReal {x : ℝ} (hx : 0 < x) :
    besselBoundsComplexIntegral (x : ℂ) = (besselSecondRescaledIntegral x : ℂ) := by
  unfold besselBoundsComplexIntegral besselSecondRescaledIntegral
  calc
    _ = ∫ u : ℝ in Ioi 0, ((besselSecondRescaledTerm x u : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0 < u := hu
      have hpos : 0 < 2 * u + u ^ 2 / x := by positivity
      have harg : besselBoundsRadicand (x : ℂ) u = ((2 * u + u ^ 2 / x : ℝ) : ℂ) := by
        simp [besselBoundsRadicand]
      rw [besselBoundsComplexTerm, harg, bessel_second_sqrt_ofReal hpos]
      simp [besselSecondRescaledTerm]
    _ = _ := integral_ofReal

theorem bessel_bounds_complex_identity_ofReal {x : ℝ} (hx : 0 < x) :
    besselBoundsComplexIntegral (x : ℂ) = besselBoundsScaledK (x : ℂ) := by
  rw [bessel_bounds_complex_integral_ofReal hx]
  unfold besselBoundsScaledK besselK1CanonicalState
  rw [bessel_second_sqrt_ofReal hx, bessel_K1_canonical_eq_laplace hx, bessel_second_laplace_ofReal]
  simpa only [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc] using
    congrArg Complex.ofReal (bessel_second_laplace_rescale hx).symm

theorem bessel_bounds_slit_preconnected : IsPreconnected Complex.slitPlane := by
  have hR := (convex_halfSpace_re_gt 0).isPreconnected
  have hU := (convex_halfSpace_im_gt 0).isPreconnected
  have hD := (convex_halfSpace_im_lt 0).isPreconnected
  have hRU := IsPreconnected.union (1 + Complex.I)
    (show 1 + Complex.I ∈ {z : ℂ | 0 < z.re} by norm_num)
    (show 1 + Complex.I ∈ {z : ℂ | 0 < z.im} by norm_num) hR hU
  have hRUD := IsPreconnected.union (1 - Complex.I)
    (show 1 - Complex.I ∈ {z : ℂ | 0 < z.re} ∪ {z : ℂ | 0 < z.im} by left; norm_num)
    (show 1 - Complex.I ∈ {z : ℂ | z.im < 0} by norm_num) hRU hD
  have heq : Complex.slitPlane =
      ({z : ℂ | 0 < z.re} ∪ {z : ℂ | 0 < z.im}) ∪ {z : ℂ | z.im < 0} := by
    ext z
    simp only [Complex.mem_slitPlane_iff, mem_union, mem_setOf_eq]
    constructor
    · rintro (hr | hi)
      · exact Or.inl (Or.inl hr)
      · rcases lt_or_gt_of_ne hi with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    · rintro ((hr | hi) | hi)
      · exact Or.inl hr
      · exact Or.inr hi.ne'
      · exact Or.inr hi.ne
  rw [heq]
  exact hRUD

/-- Exact equality with the actual physically normalized K, throughout the slit. -/
theorem bessel_bounds_complex_integral_identity {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselBoundsComplexIntegral z = Complex.exp z * besselK1CanonicalState z := by
  apply bessel_bounds_complex_integral_analytic.eqOn_of_preconnected_of_mem_closure
    bessel_bounds_scaled_K_analytic bessel_bounds_slit_preconnected
    (show (1 : ℂ) ∈ Complex.slitPlane by left; norm_num) _ hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let x : ℝ := 1 + ε / 2
  have hx : 0 < x := by dsimp [x]; linarith
  refine ⟨(x : ℂ), ⟨bessel_bounds_complex_identity_ofReal hx, ?_⟩, ?_⟩
  · simp only [mem_singleton_iff]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    dsimp [x] at hre
    linarith
  · have heq : (1 : ℂ) - (x : ℂ) = ((-ε / 2 : ℝ) : ℂ) := by
      dsimp [x]
      push_cast
      ring
    rw [dist_eq_norm, heq, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_neg (by linarith : -ε / 2 < 0)]
    linarith

#print axioms bessel_bounds_complex_integral_identity

end RWZ
