import RWZ.ExteriorJostUP

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

/-- Both physical spatial state rows at the real ray base agree with
the existing actual UP on the common damped domain. -/
theorem outgoing_up_state_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : 0 < s.re) (hd : 0 ≤ (damping s σ).re) :
    let U := GreenKernel.Volt.upClassical hs.le (by intro he; simp [he] at hs)
      (physical_potential_properties p ell hell).2.1
      (physical_potential_properties p ell hell).1
    outgoingJost p ell h σ s 0 = U.value h ∧
      outgoingPrime p ell h σ s 0 = deriv U.value h := by
  dsimp only
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hx : exteriorRayPoint h 0 σ 0 = (h:ℂ) := by simp [exteriorRayPoint]
  constructor
  · rw [←spatial_jost_ray p ell h σ 0 s,hx]
    exact spatial_jost_eq_up_real p ell hell hσ hs hd hh
  · let U := GreenKernel.Volt.upClassical hs.le hs0
      (physical_potential_properties p ell hell).2.1
      (physical_potential_properties p ell hell).1
    have he : U.value =ᶠ[𝓝 h] (fun x : ℝ => spatialJost p ell σ s (x:ℂ)) := by
      filter_upwards [eventually_gt_nhds hh] with x hx
      exact (spatial_jost_eq_up_real p ell hell hσ hs hd hx).symm
    have hf := spatial_jost_derivative_ray p ell hell hh hσ hs0 hd 0
    rw [hx] at hf
    exact (hf.comp_ofReal.congr_of_eventuallyEq he).deriv.symm

end RWZ.ExteriorJost
