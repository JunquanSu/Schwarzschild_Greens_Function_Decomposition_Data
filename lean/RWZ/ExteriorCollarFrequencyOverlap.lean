import RWZ.ExteriorCollarPhysical
import RWZ.ExteriorCollarParameter

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex
open scoped Topology

theorem damping_zero (s : ℂ) (sig : ℝ) : damping s 0 sig = ExteriorJost.damping s sig := by
  simp only [damping,vertical_speed,ExteriorJost.damping]

theorem damping_domain_convex (eta sig : ℝ) : Convex ℝ (dampingDomain eta sig) := by
  apply convex_halfSpace_gt (r := (0:ℝ))
  constructor
  · intro s t
    simp [damping,add_mul]
  · intro c s
    simp [damping,smul_mul_assoc]
    ring

def overlapDomain (eta sig : ℝ) : Set ℂ := dampingDomain eta sig ∩ dampingDomain 0 sig

theorem overlap_domain_open (eta sig : ℝ) : IsOpen (overlapDomain eta sig) :=
  (damping_domain_open eta sig).inter (damping_domain_open 0 sig)

theorem overlap_domain_preconnected (eta sig : ℝ) : IsPreconnected (overlapDomain eta sig) :=
  ((damping_domain_convex eta sig).inter (damping_domain_convex 0 sig)).isPreconnected

noncomputable def overlapPoint (sig : ℝ) : ℂ := 1-(2*sig:ℝ)*Complex.I

theorem overlap_point_control {eta sig : ℝ} (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    overlapPoint sig ∈ overlapDomain eta sig ∧ 0 < (overlapPoint sig).re := by
  have he := (abs_le.mp heta).1
  change (0 < (damping (overlapPoint sig) eta sig).re ∧
    0 < (damping (overlapPoint sig) 0 sig).re) ∧ _
  rcases hsig with rfl|rfl <;>
    simp [overlapPoint,damping,Complex.mul_re,speed_re,speed_im] <;> linarith

theorem base_eq_vertical_point (h B sig : ℝ) : base h B sig = exteriorRayPoint h 0 sig B := by
  simp [base,exteriorRayPoint]

/-- BOTH far rows are the SAME physical bank on the full connected
strict overlap, including Re s<0. The positive-real source germ was
proved by actual ODE/boundary uniqueness in Physical, not assumed. -/
theorem far_bank_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    EqOn (fun s => farJost p ell h B eta sig s 0)
      (fun s => ExteriorJost.outgoingJost p ell h sig s B) (overlapDomain eta sig) ∧
    EqOn (fun s => farPrime p ell h B eta sig s 0)
      (fun s => ExteriorJost.outgoingPrime p ell h sig s B) (overlapDomain eta sig) := by
  have ha : RayAdmissible h B eta sig := by
    exact ⟨by rwa [abs_of_pos hh],hB.le,heta,hsig⟩
  have hnew := far_parameter_holomorphic p ell hell ha 0
  have hold := ExteriorJost.outgoing_parameter_holomorphic p ell hell hh hsig B
  have hsub0 : overlapDomain eta sig ⊆ ExteriorJost.rayDampingDomain sig := by
    intro s hs
    change 0 < (ExteriorJost.damping s sig).re
    rw [←damping_zero]
    exact hs.2
  have hsub : overlapDomain eta sig ⊆ dampingDomain eta sig := fun _ hs => hs.1
  obtain ⟨hw,hwr⟩ := overlap_point_control heta hsig
  have hr : ∀ᶠ s : ℂ in 𝓝 (overlapPoint sig), 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwr
  have hu : ∀ᶠ s : ℂ in 𝓝 (overlapPoint sig), s ∈ overlapDomain eta sig :=
    (overlap_domain_open eta sig).mem_nhds hw
  have hv : (fun s => farJost p ell h B eta sig s 0) =ᶠ[𝓝 (overlapPoint sig)]
      (fun s => ExteriorJost.outgoingJost p ell h sig s B) := by
    filter_upwards [hr,hu] with s hs hsU
    rw [far_physical_open_overlap p ell hell hh hB heta hsig hs hsU.1.le hsU.2.le,
      base_eq_vertical_point,ExteriorJost.spatial_jost_ray]
  have hp : (fun s => farPrime p ell h B eta sig s 0) =ᶠ[𝓝 (overlapPoint sig)]
      (fun s => ExteriorJost.outgoingPrime p ell h sig s B) := by
    filter_upwards [hr,hu] with s hs hsU
    have hs0 : s ≠ 0 := by intro he; simp [he] at hs
    rw [far_physical_prime_overlap p ell hell hh hB heta hsig hs hsU.1.le hsU.2.le,
      base_eq_vertical_point]
    exact (ExteriorJost.spatial_jost_derivative_ray p ell hell hh hsig hs0
      (by rw [←damping_zero]; exact hsU.2.le) B).deriv
  exact ⟨(hnew.1.mono hsub).eqOn_of_preconnected_of_eventuallyEq (hold.1.mono hsub0)
      (overlap_domain_preconnected eta sig) hw hv,
    (hnew.2.mono hsub).eqOn_of_preconnected_of_eventuallyEq (hold.2.mono hsub0)
      (overlap_domain_preconnected eta sig) hw hp⟩

end RWZ.ExteriorCollar
