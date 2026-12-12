import RWZ.LowFrequencyBranchFirstFreeMatching
import RWZ.SpecialFrequencyStrengthContourPrimitive
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- The CLOSED free forcing is holomorphic throughout RHP. Its formula
has no P-denominator, so no reference-zero guard is required here. -/
theorem actual_closed_forcing_differentiable (ell : ℕ) :
    DifferentiableOn ℂ (SphericalVolterraPrimitive.forcing ell) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw0 : w≠0 := by
    intro hz
    have hh : 0 < w.re := hw
    simp only [hz,Complex.zero_re,lt_self_iff_false] at hh
  have hP := (SphericalVolterraPrimitive.P ell).differentiableAt (x:=w)
  have hPm := ((SphericalVolterraPrimitive.P ell).differentiableAt (x:= -w)).comp w differentiableAt_id.neg
  have he : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-2*z)) w :=
    Complex.differentiableAt_exp.comp w ((differentiableAt_const (-2:ℂ)).mul differentiableAt_id)
  have hQ := (SphericalVolterraPrimitive.Q ell).differentiableAt (x:=w)
  have hden : SphericalVolterraPrimitive.C ell*w^(2*ell+3)≠0 :=
    mul_ne_zero (SphericalVolterraPrimitive.constant_nonzero ell) (pow_ne_zero _ hw0)
  exact (((hPm.sub (he.mul hP)).mul hQ).div
    ((differentiableAt_const (SphericalVolterraPrimitive.C ell)).mul
      (differentiableAt_id.pow (2*ell+3))) hden).differentiableWithinAt

/-- A genuine shared primitive, defined by a finite straight-segment
integral in the right half-plane. It is not a desired exactness premise. -/
noncomputable def closedPrimitive (ell : ℕ) : ℂ → ℂ :=
  strengthContourPrimitive (SphericalVolterraPrimitive.forcing ell) 1

theorem actual_closed_primitive_derivative (ell : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (closedPrimitive ell) (SphericalVolterraPrimitive.forcing ell w) w := by
  have hS : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := actual_closed_forcing_differentiable ell
  have ha := hd.analyticOnNhd hS
  exact strength_contour_construct_primitive hS
    ((convex_halfSpace_re_gt (0:ℝ)).starConvex (by norm_num : (1:ℂ) ∈ {z : ℂ | 0 < z.re}))
    (fun z hz => (hd.differentiableAt (hS.mem_nhds hz)).hasDerivAt) ha.deriv.continuousOn hw

theorem actual_closed_primitive_one (ell : ℕ) : closedPrimitive ell 1=0 := by
  simp only [closedPrimitive,strengthContourPrimitive,sub_self,zero_mul,integral_zero]

end RWZ.LowFrequencyBranchFirst.FreePath
