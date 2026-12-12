import RWZ.HorizonUniformOutSeries
import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- The globally propagated canonical family agrees with the actual
whole-disk Frobenius series at EVERY X<0 and every nonresonant frequency.
Only primitive analytic potential data are used; no solution bound enters. -/
theorem horizon_canonical_eq_analytic_disk (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (t : ℂ) (ht : ∀ m : ℕ, 0 < m → (m:ℂ)+2*t ≠ 0) :
    EqOn (canonicalHorizon d t) (fun X : ℝ => physicalFrobeniusHorizon d.w t X) (Iio 0) := by
  have hW0 : W 0 = 0 := by
    have hh := d.zero
    rw [hdw] at hh
    simpa [physicalTaylorCoeff] using hh
  have hsource (X : ℝ) (hX : X < 0) : W (-Complex.exp (X:ℂ)) = (d.V X:ℂ) := by
    have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
      simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
    rw [←(physical_taylor_hasSum_unit_disk hW hz).tsum_eq,←hdw]
    exact d.source X hX
  let F := fun X : ℝ => physicalFrobeniusHorizon d.w t X
  let J := fun X : ℝ => physicalFrobeniusHorizonState d.w t X
  have hsys (X : ℝ) (hX : X < 0) :
      HasDerivAt F (J X) X ∧ HasDerivAt J ((t^2+(d.V X:ℂ))*F X) X := by
    have hh := physical_frobenius_horizon_system_left hW hW0 t ht X hX
    rw [←hdw,hsource X hX] at hh
    exact hh
  let a := horizonExpansionAnchor d
  have ha : a < 0 := by
    dsimp [a,horizonExpansionAnchor,horizonExpansionEnd]
    linarith [min_le_left (0:ℝ) (Real.log d.R⁻¹)]
  have hinit := continued_horizon_initial d.V d.w a t
  apply complex_scalar_ode_initial_unique_left
    (continuous_const.add (Complex.continuous_ofReal.comp d.continuous)) 0
    (fun X _ => (continued_horizon_derivative d.continuous d.w a t X).differentiableAt.hasDerivAt)
    (fun X _ => canonical_horizon_ode d t X)
    (fun X hX => (hsys X hX).1.differentiableAt.hasDerivAt) _ a ha
  · exact congrArg Prod.fst hinit
  · change deriv (continuedHorizon d.V d.w a t) a = deriv F a
    rw [(continued_horizon_derivative d.continuous d.w a t a).deriv,(hsys a ha).1.deriv]
    exact congrArg Prod.snd hinit
  · intro X hX
    apply (hsys X hX).2.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact (hsys Y hY).1.deriv

theorem horizon_rw_canonical_eq_disk (L : ℝ) (t : ℂ)
    (ht : ∀ m : ℕ, 0 < m → (m:ℂ)+2*t ≠ 0) :
    EqOn (physicalRWCanonicalHorizon L t)
      (fun X : ℝ => physicalFrobeniusHorizon (physicalRWCoeff L) t X) (Iio 0) :=
  horizon_canonical_eq_analytic_disk (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl t ht

theorem horizon_zerilli_canonical_eq_disk (lam : ℝ) (hlam : 2 ≤ lam) (t : ℂ)
    (ht : ∀ m : ℕ, 0 < m → (m:ℂ)+2*t ≠ 0) :
    EqOn (physicalZerilliCanonicalHorizon lam hlam t)
      (fun X : ℝ => physicalFrobeniusHorizon (physicalZerilliCoeff lam) t X) (Iio 0) :=
  horizon_canonical_eq_analytic_disk (physicalZerilliExpansion lam hlam) (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic (by linarith)) rfl t ht

private theorem out_exponential_normalization (w : ℕ → ℂ) (s : ℂ) (X : ℝ) :
    Complex.exp (s*(X:ℂ))*physicalFrobeniusHorizon w (-s) X =
      physicalFrobeniusSum w (-s) (-Complex.exp (X:ℂ)) := by
  unfold physicalFrobeniusHorizon
  rw [←mul_assoc,←Complex.exp_add,show s*(X:ℂ)+(-s)*(X:ℂ) = 0 by ring,
    Complex.exp_zero,one_mul]
  simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]

theorem horizon_rw_out_value_bound (L X : ℝ) (hX : X < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8)
    (hlarge : 8*horizonOutCoefficientMass (physicalComplexRW L) (Real.exp X) ≤ ‖s‖) :
    ‖Complex.exp (s*(X:ℂ))*physicalRWCanonicalHorizon L (-s) X-1‖ ≤
      8*horizonOutCoefficientMass (physicalComplexRW L) (Real.exp X)/‖s‖ := by
  have hnon : ∀ m : ℕ, 0 < m → (m:ℂ)+2*(-s) ≠ 0 := by
    intro m _
    simpa only [mul_neg,sub_eq_add_neg] using horizon_out_circle_nonresonant n hs m
  have he := horizon_rw_canonical_eq_disk L (-s) hnon hX
  dsimp only at he
  rw [he,out_exponential_normalization]
  have hz : ‖-Complex.exp (X:ℂ)‖ = Real.exp X := by simp [Complex.norm_exp]
  have hW0 : physicalComplexRW L 0 = 0 := by
    simpa [physicalRWCoeff,physicalTaylorCoeff] using physical_rw_coeff_zero L
  simpa only [physicalRWCoeff,hz] using horizon_out_circle_series_error
    (physical_complex_rw_analytic L) hW0 n hs
    (z := -Complex.exp (X:ℂ)) (by rw [hz]; exact Real.exp_lt_one_iff.mpr hX)
    (by rwa [hz])

theorem horizon_zerilli_out_value_bound (lam : ℝ) (hlam : 2 ≤ lam) (X : ℝ) (hX : X < 0)
    {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    (hlarge : 8*horizonOutCoefficientMass (physicalComplexZerilli lam) (Real.exp X) ≤ ‖s‖) :
    ‖Complex.exp (s*(X:ℂ))*physicalZerilliCanonicalHorizon lam hlam (-s) X-1‖ ≤
      8*horizonOutCoefficientMass (physicalComplexZerilli lam) (Real.exp X)/‖s‖ := by
  have hnon : ∀ m : ℕ, 0 < m → (m:ℂ)+2*(-s) ≠ 0 := by
    intro m _
    simpa only [mul_neg,sub_eq_add_neg] using horizon_out_circle_nonresonant n hs m
  have he := horizon_zerilli_canonical_eq_disk lam hlam (-s) hnon hX
  dsimp only at he
  rw [he,out_exponential_normalization]
  have hz : ‖-Complex.exp (X:ℂ)‖ = Real.exp X := by simp [Complex.norm_exp]
  have hW0 : physicalComplexZerilli lam 0 = 0 := by
    simpa [physicalZerilliCoeff,physicalTaylorCoeff] using physical_zerilli_coeff_zero lam
  simpa only [physicalZerilliCoeff,hz] using horizon_out_circle_series_error
    (physical_complex_zerilli_analytic (by linarith : 0 < lam)) hW0 n hs
    (z := -Complex.exp (X:ℂ)) (by rw [hz]; exact Real.exp_lt_one_iff.mpr hX)
    (by rwa [hz])

end RWZ
