import RWZ.SpectralContourRefinementRightMixedFinite
import Mathlib.Analysis.SpecialFunctions.Exp

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Exact elementary exponential mass used by the actual vertical sides. -/
theorem decay_integral_bound {κ R : ℝ} (hκ : 0<κ) :
    (∫ t in (0:ℝ)..R,Real.exp (-κ*t))≤1/κ := by
  have hi : IntervalIntegrable (fun t : ℝ=>Real.exp (-κ*t)) volume 0 R := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ=> -κ⁻¹*Real.exp (-κ*x)) (Real.exp (-κ*t)) t := by
    have h := ((((hasDerivAt_id t).const_mul (-κ)).exp).const_mul (-κ⁻¹))
    convert h using 1
    field_simp [hκ.ne']
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) hi
  rw [he]
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one,one_div]
  have hp : 0≤κ⁻¹*Real.exp (-κ*R) := mul_nonneg (inv_nonneg.mpr hκ.le) (Real.exp_pos _).le
  linarith

/-- Both vertical orientations retain true interval integrability under
literal y=eta*t substitution. This is used with actual component L1. -/
theorem vertical_oriented_norm_bound (f : ℂ→ℂ) (σ η R C κ : ℝ)
    (hη : η=1 ∨ η= -1) (hR : 0<R) (hC : 0≤C) (hκ : 0<κ)
    (hi : IntervalIntegrable (fun y=>f (point σ R y)) volume 0 (η*R))
    (hb : ∀ t∈Icc 0 R,‖f (point σ R (η*t))‖≤C/R*Real.exp (-κ*t)) :
    ‖vEdge f σ R 0 (η*R)‖≤C/(κ*R) := by
  let g := fun t : ℝ=>f (point σ R (η*t))
  have hg : IntervalIntegrable g volume 0 R := by
    rcases hη with rfl|rfl
    · simpa only [g,one_mul] using hi
    · have hh := IntervalIntegrable.iff_comp_neg.mp hi
      simpa only [neg_one_mul,neg_zero,neg_neg,g] using hh
  have he : ‖vEdge f σ R 0 (η*R)‖=‖∫ t in (0:ℝ)..R,g t‖ := by
    rcases hη with rfl|rfl
    · simp only [vEdge,g,one_mul]
    · simp only [vEdge,g,neg_one_mul]
      rw [intervalIntegral.integral_comp_neg (f:=fun y : ℝ=>f (point σ R y))]
      simp only [neg_zero]
      rw [intervalIntegral.integral_symm (-R) 0,norm_neg]
  rw [he]
  calc
    _ ≤ ∫ t in (0:ℝ)..R,‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hR.le
    _ ≤ ∫ t in (0:ℝ)..R,C/R*Real.exp (-κ*t) :=
      intervalIntegral.integral_mono_on hR.le hg.norm (by apply Continuous.intervalIntegrable;fun_prop) hb
    _ = (C/R)*(∫ t in (0:ℝ)..R,Real.exp (-κ*t)) := intervalIntegral.integral_const_mul _ _
    _ ≤ (C/R)*(1/κ) := mul_le_mul_of_nonneg_left (decay_integral_bound hκ) (div_nonneg hC hR.le)
    _ = _ := by ring

theorem horizontal_norm_bound (f : ℂ→ℂ) (σ η R C κ : ℝ) (hR : 0<R)
    (hb : ∀ x∈Icc 0 R,‖f (point σ x (η*R))‖≤C/R*Real.exp (-κ*R)) :
    ‖hEdge f σ 0 R (η*R)‖≤C*Real.exp (-κ*R) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=R) (f:=fun x=>f (point σ x (η*R))) (C:=C/R*Real.exp (-κ*R)) (by
      intro x hx
      rw [uIoc_of_le hR.le] at hx
      exact hb x ⟨hx.1.le,hx.2⟩)
  change ‖hEdge f σ 0 R (η*R)‖≤_ at h
  rw [sub_zero,abs_of_pos hR] at h
  convert h using 1
  field_simp [hR.ne']

end RWZ.SpectralContourRefinement.RightMixed
