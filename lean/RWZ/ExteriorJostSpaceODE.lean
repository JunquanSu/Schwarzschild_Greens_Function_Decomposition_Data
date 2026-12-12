import RWZ.ExteriorJostSpaceShift
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Complex
open scoped Topology

theorem complex_derivative_from_real_line {f : ℂ → ℂ} {a v b : ℂ} {t : ℝ}
    (hv : v ≠ 0) (hf : DifferentiableAt ℂ f (a+v*(t:ℂ)))
    (hl : HasDerivAt (fun u : ℝ => f (a+v*(u:ℂ))) (v*b) t) :
    HasDerivAt f b (a+v*(t:ℂ)) := by
  have hg : HasDerivAt (fun w : ℂ => a+v*w) v (t:ℂ) := by
    simpa only [mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul v).const_add a
  have hc := hf.hasDerivAt.comp (t:ℂ) hg
  have he := hc.comp_ofReal.unique hl
  have hh : deriv f (a+v*(t:ℂ)) = b := mul_right_cancel₀ hv (he.trans (mul_comm v b))
  simpa only [hh] using hf.hasDerivAt

theorem ray_affine_identity (h σ t : ℝ) :
    exteriorRayPoint h 0 σ t = (h:ℂ)+speed σ*(t:ℂ) := by
  unfold exteriorRayPoint speed
  push_cast
  ring

theorem spatial_jost_derivative_ray (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    HasDerivAt (spatialJost p ell σ s) (outgoingPrime p ell h σ s t) (exteriorRayPoint h 0 σ t) := by
  have hY : exteriorRayPoint h 0 σ t ∈ exteriorRightHalfPlane := by
    change 0 < (exteriorRayPoint h 0 σ t).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hh
  have hf := (spatial_jost_holomorphic p ell hell hσ hs hd _ hY).differentiableAt
  have he : (fun u : ℝ => spatialJost p ell σ s ((h:ℂ)+speed σ*(u:ℂ))) =
      outgoingJost p ell h σ s := by
    funext u
    rw [←ray_affine_identity,spatial_jost_ray]
  rw [ray_affine_identity] at hf ⊢
  apply complex_derivative_from_real_line (speed_ne_zero hσ) hf
  rw [he]
  exact outgoing_derivative p ell hell hh hσ hs hd t

theorem spatial_jost_second_derivative_ray (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    HasDerivAt (deriv (spatialJost p ell σ s))
      ((s^2+exteriorPotential p ell (exteriorRayPoint h 0 σ t))*
        spatialJost p ell σ s (exteriorRayPoint h 0 σ t)) (exteriorRayPoint h 0 σ t) := by
  have hY : exteriorRayPoint h 0 σ t ∈ exteriorRightHalfPlane := by
    change 0 < (exteriorRayPoint h 0 σ t).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hh
  have hf := ((spatial_jost_holomorphic p ell hell hσ hs hd).deriv _ hY).differentiableAt
  have he : (fun u : ℝ => deriv (spatialJost p ell σ s) ((h:ℂ)+speed σ*(u:ℂ))) =
      outgoingPrime p ell h σ s := by
    funext u
    rw [←ray_affine_identity]
    exact (spatial_jost_derivative_ray p ell hell hh hσ hs hd u).deriv
  rw [ray_affine_identity] at hf ⊢
  apply complex_derivative_from_real_line (speed_ne_zero hσ) hf
  rw [he,←ray_affine_identity,spatial_jost_ray]
  simpa only [mul_assoc] using outgoing_prime_derivative p ell hell hh hσ hs hd t

theorem spatial_ray_representation (X : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    exteriorRayPoint X.re 0 σ (σ*X.im) = X := by
  rcases hσ with rfl|rfl <;> apply Complex.ext <;> simp [exteriorRayPoint]

/-- Actual complex spatial ODE, obtained from the constructed vertical
state and proved spatial holomorphy on the physical exterior branch. -/
theorem spatial_jost_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s X : ℂ} (hX : 0 < X.re) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    HasDerivAt (deriv (spatialJost p ell σ s))
      ((s^2+exteriorPotential p ell X)*spatialJost p ell σ s X) X := by
  simpa only [spatial_ray_representation X hσ] using
    spatial_jost_second_derivative_ray p ell hell hX hσ hs hd (σ*X.im)

end RWZ.ExteriorJost
