import RWZ.ExteriorJostSpaceInfinity
import RWZ.ExteriorJostBoundaryUnique

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def reflectedSpatialJost (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  spatialJost p ell σ s ((-x:ℝ):ℂ)

theorem reflected_spatial_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ x : ℝ} {s : ℂ} (hx : x < 0) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    HasDerivAt (reflectedSpatialJost p ell σ s)
      (-deriv (spatialJost p ell σ s) ((-x:ℝ):ℂ)) x := by
  have hX : ((-x:ℝ):ℂ) ∈ exteriorRightHalfPlane := by
    change 0 < -x
    linarith
  have he := ((spatial_jost_holomorphic p ell hell hσ hs hd _ hX).differentiableAt.hasDerivAt.comp_ofReal).scomp
    x (hasDerivAt_id x).neg
  simpa only [neg_smul,one_smul] using he

theorem reflected_spatial_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ x : ℝ} {s : ℂ} (hx : x < 0) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    HasDerivAt (deriv (reflectedSpatialJost p ell σ s))
      ((s^2+(physicalPotential p ell (-x):ℂ))*reflectedSpatialJost p ell σ s x) x := by
  have heq : deriv (reflectedSpatialJost p ell σ s) =ᶠ[𝓝 x]
      (fun y => -deriv (spatialJost p ell σ s) ((-y:ℝ):ℂ)) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact (reflected_spatial_derivative p ell hell hy hσ hs hd).deriv
  have ho := spatial_jost_ode p ell hell (X := ((-x:ℝ):ℂ))
    (by change 0 < -x; linarith) hσ hs hd
  have he := ((ho.comp_ofReal.scomp x (hasDerivAt_id x).neg).neg).congr_of_eventuallyEq heq
  simpa only [neg_smul,one_smul,neg_neg,reflectedSpatialJost,
    exterior_potential_real p ell hell (-x) (neg_pos.mpr hx)] using he

/-- Actual equality with the existing constructed UP on the common
REAL damped domain. The proof uses the derived complex spatial ODE,
both real unit limits, and endpoint uniqueness; no bank identification
or contour rotation is imported as a premise. -/
theorem spatial_jost_eq_up_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) {x : ℝ} (hx : 0 < x) :
    spatialJost p ell σ s (x:ℂ) =
      (GreenKernel.Volt.upClassical hs.le (by intro he; simp [he] at hs)
        (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1).value x := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  let V := GreenKernel.reflectedPotential (physicalPotential p ell)
  have hi : Integrable V := GreenKernel.reflectedPotential_integrable
    (physical_potential_properties p ell hell).2.1
  have hc : Continuous V := (physical_potential_properties p ell hell).1.comp continuous_neg
  let f := reflectedSpatialJost p ell σ s
  let g := complexHorizonIN V s
  have hrows := spatial_real_unit_rows p ell hell hσ hs0 hd
  have hfunit : Tendsto (fun y => f y/Complex.exp (s*(y:ℂ))) atBot (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,reflectedSpatialJost,f]
      using hrows.1.comp tendsto_neg_atBot_atTop
  have hfprime : Tendsto (fun y => deriv f y/(s*Complex.exp (s*(y:ℂ)))) atBot (𝓝 1) := by
    have ht := hrows.2.comp tendsto_neg_atBot_atTop
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with y hy
    rw [(reflected_spatial_derivative p ell hell hy hσ hs0 hd).deriv]
    simp only [Complex.ofReal_neg,mul_neg,neg_neg]
    field_simp
  have hgunit := GreenKernel.Volt.in_unit_boundary hs.le hs0 hi hc
  have hgprime := GreenKernel.Volt.in_derivative_unit_boundary hs.le hs0 hi hc
  have he := left_unit_state_unique (a := fun y => s^2+(V y:ℂ)) (by fun_prop) 0 s hs
    (f := f) (g := g)
    (fun y hy => (reflected_spatial_derivative p ell hell hy hσ hs0 hd).differentiableAt.hasDerivAt)
    (fun y hy => reflected_spatial_ode p ell hell hy hσ hs0 hd)
    (fun y _ => (GreenKernel.Volt.in_derivative hs.le hs0 hi hc y).differentiableAt.hasDerivAt)
    (fun y _ => GreenKernel.Volt.in_second_derivative hs.le hs0 hi hc y)
    hfunit hfprime hgunit hgprime
  have hh := he (show -x < 0 by linarith)
  change spatialJost p ell σ s ((- -x:ℝ):ℂ) = complexHorizonIN V s (-x) at hh
  simpa only [neg_neg] using hh

end RWZ.ExteriorJost
