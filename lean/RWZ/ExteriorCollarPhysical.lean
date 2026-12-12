import RWZ.ExteriorCollarOverlap
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex
open scoped Topology

theorem spatial_zero_potential (p : Parity) (ell : ℕ) (X : ℂ) {sig u : ℝ}
    (hsig : sig = 1 ∨ sig = -1) (hu : u ≤ 0) :
    spatialPotential p ell X 0 sig u = ExteriorJost.basePotential p ell X sig u := by
  have hv : speed 0 sig = ExteriorJost.speed sig := vertical_speed sig
  have hv2 : (speed 0 sig)^2 = -1 := by
    rcases hsig with rfl|rfl <;> norm_num [speed,Complex.I_sq]
  have hp : forwardPoint X 0 sig |u| = ExteriorJost.linePoint X sig u := by
    unfold forwardPoint ExteriorJost.linePoint
    rw [abs_of_nonpos hu,hv]
    push_cast
    ring
  simp only [spatialPotential,ExteriorJost.basePotential,hp,hv2,neg_one_mul]

/-- Exact eta=0 identification uses causal locality of the actual
ordered kernel. It does not invoke an asymptotic uniqueness claim. -/
theorem spatial_zero_is_vertical (p : Parity) (ell : ℕ) (X s : ℂ) {sig : ℝ}
    (hsig : sig = 1 ∨ sig = -1) :
    spatialJost p ell 0 sig s X = ExteriorJost.spatialJost p ell sig s X := by
  unfold spatialJost ExteriorJost.spatialJost
  rw [envelope_local (fun u hu => spatial_zero_potential p ell X hsig hu)
    (damping s 0 sig) (le_refl 0)]
  simp only [damping,vertical_speed,ExteriorJost.damping]

theorem spatial_zero_prime_is_vertical (p : Parity) (ell : ℕ) (X s : ℂ) {sig : ℝ}
    (hsig : sig = 1 ∨ sig = -1) :
    deriv (spatialJost p ell 0 sig s) X = deriv (ExteriorJost.spatialJost p ell sig s) X := by
  have he : spatialJost p ell 0 sig s = ExteriorJost.spatialJost p ell sig s :=
    funext (fun X => spatial_zero_is_vertical p ell X s hsig)
  rw [he]

/-- The first genuine physical bridge: equality of separately
constructed far paths on their common damped physical domain. -/
theorem far_physical_open_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (hh : 0 < h) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s eta sig).re) (hd0 : 0 ≤ (damping s 0 sig).re) :
    farJost p ell h B eta sig s 0 = ExteriorJost.spatialJost p ell sig s (base h B sig) := by
  rw [←far_spatial_value,spatial_tilt_overlap p ell hell hh hB heta hsig hs hd hd0,
    spatial_zero_is_vertical p ell _ s hsig]

theorem spatial_base_representation (X : ℂ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1) :
    base X.re (sig*X.im) sig = X := by
  rcases hsig with rfl|rfl <;> apply Complex.ext <;> simp [base]

theorem spatial_physical_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {eta sig : ℝ} {s : ℂ} (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1)
    (hs : 0 < s.re) (hd : 0 ≤ (damping s eta sig).re) (hd0 : 0 ≤ (damping s 0 sig).re) :
    EqOn (spatialJost p ell eta sig s) (ExteriorJost.spatialJost p ell sig s) (spatialDomain sig) := by
  intro X hX
  have he := spatial_tilt_overlap p ell hell hX.1 hX.2 heta hsig hs hd hd0
  rw [spatial_base_representation X hsig,spatial_zero_is_vertical p ell X s hsig] at he
  exact he

theorem far_physical_prime_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (hh : 0 < h) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s eta sig).re) (hd0 : 0 ≤ (damping s 0 sig).re) :
    farPrime p ell h B eta sig s 0 = deriv (ExteriorJost.spatialJost p ell sig s) (base h B sig) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hX := base_mem_domain hh hB hsig
  rw [←far_spatial_prime p ell hell hX heta hsig hs0 hd]
  have heq : spatialJost p ell eta sig s =ᶠ[𝓝 (base h B sig)] ExteriorJost.spatialJost p ell sig s := by
    filter_upwards [(spatial_domain_open sig).mem_nhds hX] with X hX
    exact spatial_physical_overlap p ell hell heta hsig hs hd hd0 hX
  exact heq.deriv_eq

end RWZ.ExteriorCollar
