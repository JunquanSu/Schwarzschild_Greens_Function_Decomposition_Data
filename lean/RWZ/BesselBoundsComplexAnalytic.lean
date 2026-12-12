import RWZ.BesselBoundsComplex
import Mathlib.Analysis.Complex.Liouville

/-! Locally dominated holomorphy of the actual scaled integral on the whole
principal slit. Cauchy estimates control integrand derivatives on smaller
circles; no lower bound near a moving radicand zero is assumed. -/
namespace RWZ
open Complex Filter MeasureTheory Set Metric
open scoped Topology

noncomputable def besselBoundsComplexMajorant (r u : ℝ) : ℝ :=
  Real.exp (-u) * (1 + 2 * u + u ^ 2 / r)

noncomputable def besselBoundsComplexDerivTerm (z : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) *
    ((besselSecondSqrt (besselBoundsRadicand z u) * ((besselBoundsRadicand z u)⁻¹ / 2)) *
      (-(u : ℂ) ^ 2 / z ^ 2))

theorem bessel_bounds_complex_majorant_integrable (r : ℝ) :
    IntegrableOn (besselBoundsComplexMajorant r) (Ioi 0) := by
  have h := ((bessel_second_power_exp_integrable 0).add
    ((bessel_second_power_exp_integrable 1).const_mul 2)).add
    ((bessel_second_power_exp_integrable 2).div_const r)
  change Integrable (besselBoundsComplexMajorant r) (volume.restrict (Ioi (0 : ℝ)))
  convert h using 1
  funext u
  dsimp [besselBoundsComplexMajorant]
  ring

theorem bessel_bounds_complex_term_bound {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {r u : ℝ} (hr : 0 < r) (hzr : r ≤ ‖z‖) (hu : 0 < u) :
    ‖besselBoundsComplexTerm z u‖ ≤ besselBoundsComplexMajorant r u := by
  have hq : ‖besselBoundsRadicand z u‖ ≤ 2 * u + u ^ 2 / r := by
    calc
      _ ≤ ‖2 * (u : ℂ)‖ + ‖(u : ℂ) ^ 2 / z‖ := norm_add_le _ _
      _ = 2 * u + u ^ 2 / ‖z‖ := by
        simp [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
      _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg u) hr hzr) _
  have hs := bessel_bounds_sqrt_norm_sq (bessel_bounds_radicand_slit hz hu)
  have hroot : ‖besselSecondSqrt (besselBoundsRadicand z u)‖ ≤
      1 + 2 * u + u ^ 2 / r := by
    have := sq_nonneg (‖besselSecondSqrt (besselBoundsRadicand z u)‖ - 1)
    nlinarith
  rw [besselBoundsComplexTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le

theorem bessel_bounds_complex_term_continuousOn {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousOn (besselBoundsComplexTerm z) (Ioi 0) := by
  intro u hu
  have hq : ContinuousAt (besselBoundsRadicand z) u := by unfold besselBoundsRadicand; fun_prop
  have hs := (bessel_bounds_sqrt_analytic _ (bessel_bounds_radicand_slit hz hu)).continuousAt.comp hq
  have he : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)) u := by fun_prop
  exact (he.mul hs).continuousWithinAt

theorem bessel_bounds_complex_deriv_term_continuousOn {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousOn (besselBoundsComplexDerivTerm z) (Ioi 0) := by
  intro u hu
  have hq : ContinuousAt (besselBoundsRadicand z) u := by unfold besselBoundsRadicand; fun_prop
  have hs := (bessel_bounds_sqrt_analytic _ (bessel_bounds_radicand_slit hz hu)).continuousAt.comp hq
  have hi := hq.inv₀ (Complex.slitPlane_ne_zero (bessel_bounds_radicand_slit hz hu))
  have he : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)) u := by fun_prop
  have hp : ContinuousAt (fun t : ℝ => -(t : ℂ) ^ 2 / z ^ 2) u := by fun_prop
  exact (he.mul ((hs.mul (hi.div_const 2)).mul hp)).continuousWithinAt

theorem bessel_bounds_complex_integrable {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (besselBoundsComplexTerm z) (Ioi 0) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  apply (bessel_bounds_complex_majorant_integrable ‖z‖).mono'
  · exact (bessel_bounds_complex_term_continuousOn hz).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_bounds_complex_term_bound hz hn le_rfl hu

/-- Actual holomorphy on the full slit is obtained before invoking identity. -/
theorem bessel_bounds_complex_integral_analytic :
    AnalyticOnNhd ℂ besselBoundsComplexIntegral Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  let r : ℝ := ‖z‖ / 2
  have hr : 0 < r := by
    dsimp [r]
    exact half_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz))
  let U : Set ℂ := Complex.slitPlane ∩ {w | r < ‖w‖}
  have hU : IsOpen U := Complex.isOpen_slitPlane.inter (isOpen_lt continuous_const continuous_norm)
  have hzU : z ∈ U := ⟨hz, by dsimp [r] at hr ⊢; linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  let ε := δ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall (x : ℂ) (hx : x ∈ ball z ε) : closedBall x ε ⊆ U := by
    intro w hw
    apply hball
    have hx' : dist x z < ε := hx
    have hw' : dist w x ≤ ε := hw
    have htri := dist_triangle w x z
    change dist w z < δ
    dsimp [ε] at *
    linarith
  have hsmall0 (x : ℂ) (hx : x ∈ ball z ε) : x ∈ U :=
    hsmall x hx (mem_closedBall_self hε.le)
  have hdiff (u : ℝ) (hu : 0 < u) : DifferentiableOn ℂ
      (fun x => besselBoundsComplexTerm x u) U := by
    intro x hx
    exact (bessel_bounds_complex_term_hasDerivAt hx.1 hu).differentiableAt.differentiableWithinAt
  have hbound (u : ℝ) (hu : 0 < u) (x : ℂ) (hx : x ∈ ball z ε) :
      ‖besselBoundsComplexDerivTerm x u‖ ≤ besselBoundsComplexMajorant r u / ε := by
    rw [show besselBoundsComplexDerivTerm x u = deriv (fun w => besselBoundsComplexTerm w u) x from
      (bessel_bounds_complex_term_hasDerivAt (hsmall0 x hx).1 hu).deriv.symm]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε
      ((hdiff u hu).diffContOnCl_ball (hsmall x hx))
    intro w hw
    have hwU := hsmall x hx (sphere_subset_closedBall hw)
    exact bessel_bounds_complex_term_bound hwU.1 hr hwU.2.le hu
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := z) (ε := ε)
    (F := besselBoundsComplexTerm) (F' := besselBoundsComplexDerivTerm)
    (bound := fun u => besselBoundsComplexMajorant r u / ε) hε
    (by
      filter_upwards [ball_mem_nhds z hε] with x hx
      exact (bessel_bounds_complex_term_continuousOn (hsmall0 x hx).1).aestronglyMeasurable measurableSet_Ioi)
    (bessel_bounds_complex_integrable hz)
    ((bessel_bounds_complex_deriv_term_continuousOn hz).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hbound u hu)
    ((bessel_bounds_complex_majorant_integrable r).div_const ε)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro x hx
      exact bessel_bounds_complex_term_hasDerivAt (hsmall0 x hx).1 hu)
  exact h.2.differentiableAt.differentiableWithinAt

end RWZ
