import RWZ.CriticalExteriorDomain
import RWZ.ExteriorInverseUniform

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- The actual principal inverse cannot reset at another imaginary period. -/
theorem exterior_critical_tail_rho_lower {X : ℂ} (hX : 0 < X.re) :
    X.im-Real.pi ≤ ‖exteriorComplexRho X‖ := by
  have hi := congrArg Complex.im (exterior_complex_inverse X hX).2
  simp only [exteriorComplexTortoise,Complex.add_im,Complex.log_im] at hi
  have harg := Complex.arg_le_pi (exteriorComplexRho X-1)
  have him := Complex.im_le_norm (exteriorComplexRho X)
  linarith only [hi,harg,him]

noncomputable def exteriorCriticalTailPoint (h y : ℝ) : ℂ :=
  (h:ℂ)+Complex.I*(y:ℂ)

theorem exterior_critical_tail_point_re (h y : ℝ) : (exteriorCriticalTailPoint h y).re = h := by
  simp [exteriorCriticalTailPoint,Complex.mul_re]

theorem exterior_critical_tail_point_im (h y : ℝ) : (exteriorCriticalTailPoint h y).im = y := by
  simp [exteriorCriticalTailPoint,Complex.mul_im]

theorem exterior_critical_tail_distance {h y : ℝ} (hh : 0 ≤ h) (hy : Real.pi ≤ y) :
    ‖exteriorCriticalTailPoint h y-criticalExteriorDomainPoint‖ ≤ h+(y-Real.pi) := by
  have he : exteriorCriticalTailPoint h y-criticalExteriorDomainPoint =
      (h:ℂ)+Complex.I*((y-Real.pi:ℝ):ℂ) := by
    unfold exteriorCriticalTailPoint criticalExteriorDomainPoint
    push_cast
    ring
  rw [he]
  have hn := norm_add_le (h:ℂ) (Complex.I*((y-Real.pi:ℝ):ℂ))
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hh,abs_of_nonneg (sub_nonneg.mpr hy)] using hn

end RWZ
