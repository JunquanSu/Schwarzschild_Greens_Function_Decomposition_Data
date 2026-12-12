import RWZ.LambertDisk
import RWZ.CauchyRemainder
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace RWZ
open Complex Set Metric Filter
open scoped Topology

/-- Quantitative dependence of the constructed physical inverse on z.
The exponential factor is bounded on the actual fixed-point disk. -/
theorem physical_lambert_parameter_bound (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖physicalLambertT z-physicalLambertT w‖ ≤ ‖z-w‖/(1-‖z‖) := by
  have hfz := physical_lambert_fixed z hz
  have hfw := physical_lambert_fixed w hw
  have htz : ‖physicalLambertT z‖ ≤ 1 := hfz.2.trans hz.le
  have htw : ‖physicalLambertT w‖ ≤ 1 := hfw.2.trans hw.le
  have he : physicalLambertT z-physicalLambertT w =
      (lambertPhi z (physicalLambertT z)-lambertPhi z (physicalLambertT w))+
        lambertPhi (z-w) (physicalLambertT w) := by
    dsimp [lambertPhi]
    nth_rw 1 [hfz.1]
    nth_rw 1 [hfw.1]
    ring
  have hb : ‖physicalLambertT z-physicalLambertT w‖ ≤
      ‖z‖*‖physicalLambertT z-physicalLambertT w‖+‖z-w‖ := by
    calc
      _ = ‖(lambertPhi z (physicalLambertT z)-lambertPhi z (physicalLambertT w))+
        lambertPhi (z-w) (physicalLambertT w)‖ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (lambert_phi_lipschitz z _ _ htz htw) (lambert_phi_bound _ _ htw))
  apply (le_div_iff₀ (sub_pos.mpr hz)).mpr
  nlinarith

theorem physical_lambert_continuousAt (z : ℂ) (hz : ‖z‖ < 1) :
    ContinuousAt physicalLambertT z := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hgap : 0 < 1-‖z‖ := sub_pos.mpr hz
  refine ⟨min ((1-‖z‖)/2) (ε*(1-‖z‖)),lt_min (by positivity) (mul_pos hε hgap),?_⟩
  intro w hw
  rw [dist_eq_norm] at hw ⊢
  have hw1 := hw.trans_le (min_le_left _ _)
  have hw2 := hw.trans_le (min_le_right _ _)
  have hn : ‖w‖ ≤ ‖w-z‖+‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w-z) z
  have hwD : ‖w‖ < 1 := by linarith
  have hb := physical_lambert_parameter_bound z w hz hwD
  rw [norm_sub_rev (physicalLambertT z),norm_sub_rev z] at hb
  exact hb.trans_lt ((div_lt_iff₀ hgap).mpr hw2)

theorem physical_complex_rho_ne_zero (z : ℂ) (hz : ‖z‖ < 1) :
    physicalComplexRho z ≠ 0 := by
  intro he
  have h := physical_complex_rho_re_positive z hz
  rw [he] at h
  simpa using h

/-- The constructed inverse is complex differentiable throughout the physical
open disk. The inverse derivative follows from the proved continuous inverse,
with a nonzero derivative of t exp(1-t). -/
theorem physical_lambert_derivative (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt physicalLambertT
      (Complex.exp (1-physicalLambertT z)*(1-physicalLambertT z))⁻¹ z := by
  have he := (Complex.hasDerivAt_exp (1-physicalLambertT z)).comp
    (physicalLambertT z) ((hasDerivAt_const (physicalLambertT z) (1:ℂ)).sub
      (hasDerivAt_id (physicalLambertT z)))
  have hd : HasDerivAt (fun t : ℂ => t*Complex.exp (1-t))
      (Complex.exp (1-physicalLambertT z)*(1-physicalLambertT z)) (physicalLambertT z) := by
    convert (hasDerivAt_id (physicalLambertT z)).mul he using 1
    dsimp
    ring
  have hnon : Complex.exp (1-physicalLambertT z)*(1-physicalLambertT z) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (physical_complex_rho_ne_zero z hz)
  apply HasDerivAt.of_local_left_inverse (physical_lambert_continuousAt z hz) hd hnon
  have hneigh : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 := (continuous_norm.continuousAt.tendsto).eventually
    (eventually_lt_nhds hz)
  filter_upwards [hneigh] with w hw
  simpa only [physicalComplexRho,sub_sub_cancel] using physical_complex_rho_inverse w hw

theorem physical_lambert_differentiable :
    DifferentiableOn ℂ physicalLambertT (Metric.ball (0:ℂ) 1) := by
  intro z hz
  exact (physical_lambert_derivative z (by simpa only [mem_ball,dist_zero_right] using hz)).differentiableAt.differentiableWithinAt

theorem physical_lambert_analytic :
    AnalyticOnNhd ℂ physicalLambertT (Metric.ball (0:ℂ) 1) :=
  physical_lambert_differentiable.analyticOnNhd isOpen_ball

theorem physical_complex_rho_analytic :
    AnalyticOnNhd ℂ physicalComplexRho (Metric.ball (0:ℂ) 1) :=
  analyticOnNhd_const.sub physical_lambert_analytic
end RWZ
