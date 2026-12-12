import RWZ.BesselBoundsEnergy
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual I1/K1 states on both imaginary rays, derived from their ODE. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselBoundsDirection (upper : Bool) : ℂ :=
  if upper then Complex.I else -Complex.I

theorem bessel_bounds_direction_sq (upper : Bool) :
    besselBoundsDirection upper ^ 2 = -1 := by
  cases upper <;> simp [besselBoundsDirection]

theorem bessel_bounds_direction_norm (upper : Bool) :
    ‖besselBoundsDirection upper‖ = 1 := by
  cases upper <;> simp [besselBoundsDirection]

theorem bessel_bounds_ray_slit (upper : Bool) {y : ℝ} (hy : 1 ≤ y) :
    besselBoundsDirection upper * (y : ℂ) ∈ Complex.slitPlane := by
  have hn : y ≠ 0 := by linarith
  cases upper <;> simp [besselBoundsDirection, Complex.mem_slitPlane_iff, hn]

noncomputable def besselBoundsRayValue (second upper : Bool) (y : ℝ) : ℂ :=
  besselBoundsState second (besselBoundsDirection upper * (y : ℂ))

noncomputable def besselBoundsRayFirst (second upper : Bool) (y : ℝ) : ℂ :=
  besselBoundsFirst second (besselBoundsDirection upper * (y : ℂ)) * besselBoundsDirection upper

theorem bessel_bounds_ray_value_hasDerivAt (second upper : Bool) {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt (besselBoundsRayValue second upper) (besselBoundsRayFirst second upper y) y := by
  simpa only [besselBoundsRayValue, besselBoundsRayFirst, mul_one, Function.comp_apply] using
    ((bessel_bounds_state_hasDerivAt second (bessel_bounds_ray_slit upper hy)).comp
    (y : ℂ) ((hasDerivAt_id (y : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal

theorem bessel_bounds_ray_first_hasDerivAt (second upper : Bool) {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt (besselBoundsRayFirst second upper)
      (-besselBoundsRayValue second upper y + (3 / (4 * y ^ 2) : ℝ) •
        besselBoundsRayValue second upper y) y := by
  have h := (((bessel_bounds_first_hasDerivAt second (bessel_bounds_ray_slit upper hy)).comp
    (y : ℂ) ((hasDerivAt_id (y : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal).mul_const
      (besselBoundsDirection upper)
  convert h using 1
  dsimp only [besselBoundsRayValue]
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [Complex.real_smul]
  push_cast
  have hd := bessel_bounds_direction_sq upper
  rw [mul_pow, hd]
  calc
    -besselBoundsState second (besselBoundsDirection upper * ↑y) +
        3 / (4 * (↑y : ℂ) ^ 2) * besselBoundsState second (besselBoundsDirection upper * ↑y) =
      ((1 + 3 / (4 * (-1 * (↑y : ℂ) ^ 2))) * (-1)) *
        besselBoundsState second (besselBoundsDirection upper * ↑y) := by field_simp; ring
    _ = _ := by rw [← hd]; ring

theorem bessel_bounds_ray_first_norm (second upper : Bool) (y : ℝ) :
    ‖besselBoundsRayFirst second upper y‖ =
      ‖besselBoundsFirst second (besselBoundsDirection upper * (y : ℂ))‖ := by
  simp [besselBoundsRayFirst, norm_mul, bessel_bounds_direction_norm]

/-- Actual finite two-row anchor, independent of the strip height. -/
noncomputable def besselBoundsAnchor (second upper : Bool) : ℝ :=
  besselBoundsEnergy (besselBoundsState second (besselBoundsDirection upper))
    (besselBoundsFirst second (besselBoundsDirection upper))

theorem bessel_bounds_anchor_nonneg (second upper : Bool) :
    0 ≤ besselBoundsAnchor second upper := bessel_bounds_energy_nonneg _ _

/-- The same explicit energy estimate holds on both infinite imaginary rays. -/
theorem bessel_bounds_actual_ray_energy (second upper : Bool) {y : ℝ} (hy : 1 ≤ y) :
    besselBoundsEnergy
      (besselBoundsState second (besselBoundsDirection upper * (y : ℂ)))
      (besselBoundsFirst second (besselBoundsDirection upper * (y : ℂ))) ≤
        Real.exp (3 / 4) * besselBoundsAnchor second upper := by
  have h := bessel_bounds_ray_energy_comparison
    (fun _ hx => bessel_bounds_ray_value_hasDerivAt second upper hx)
    (fun _ hx => bessel_bounds_ray_first_hasDerivAt second upper hx) hy
  simpa [besselBoundsEnergy, besselBoundsRayValue, bessel_bounds_ray_first_norm,
    besselBoundsAnchor] using h

end RWZ
