import RWZ.StaticInfinityComplexState
import RWZ.ExteriorMatchingEndpointTransferUnique

namespace RWZ.StaticInfinityComplex
open Set Filter Complex
open scoped Topology

/-- The explicit complex-path construction restricts to the SAME frozen
physical static infinity field on every positive real coordinate. -/
theorem actual_real_rows (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    value ell (x:ℂ)=(staticInfinityMode .axial ell x:ℂ) ∧
      first ell (x:ℂ)=((deriv (staticInfinityMode .axial ell) x:ℝ):ℂ) := by
  have hZ : (x:ℂ)∈domain := hx
  let c : ℂ := (x:ℂ)-1
  let w : ℝ → ℂ := fun t => c*(exteriorPotential .axial ell (point (x:ℂ) t)-1)
  let q : ℝ → ℂ := fun t => (stateAt ell (x:ℂ) t).1
  let p : ℝ → ℂ := fun t => (stateAt ell (x:ℂ) t).2
  let f : ℝ → ℂ := fun t => (staticInfinityMode .axial ell (1+t*(x-1)):ℂ)
  let g : ℝ → ℂ := fun t => ((deriv (staticInfinityMode .axial ell) (1+t*(x-1)):ℝ):ℂ)
  have hpot : Continuous (fun t => exteriorPotential .axial ell (point (x:ℂ) t)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      ((exterior_potential_analytic .axial ell hell _ (Or.inl (point_mem hZ t))).continuousAt.comp
        ((point_joint_continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)))
  have hw : Continuous w := continuous_const.mul (hpot.sub continuous_const)
  have hq (t : ℝ) (_ht : t∈Icc 0 1) : HasDerivAt q (c*p t) t :=
    (stateAt_hasDeriv ell hell hZ t).fst
  have hp (t : ℝ) (_ht : t∈Icc 0 1) : HasDerivAt p (c*q t+w t*q t) t := by
    have hd : HasDerivAt p (((x:ℂ)-1)*exteriorPotential .axial ell (point (x:ℂ) t)*(stateAt ell (x:ℂ) t).1) t :=
      (stateAt_hasDeriv ell hell hZ t).snd
    apply hd.congr_deriv
    dsimp [c,q,w]
    ring
  have hpoint (t : ℝ) (ht : t∈Icc 0 1) :
      point (x:ℂ) t=((1+t*(x-1):ℝ):ℂ) := by
    simp [point,clamp_of_mem ht]
  have hcoord (t : ℝ) : HasDerivAt (fun u : ℝ => 1+u*(x-1)) (x-1) t := by
    simpa [add_comm] using ((hasDerivAt_id t).mul_const (x-1)).const_add 1
  have hf (t : ℝ) (_ht : t∈Icc 0 1) : HasDerivAt f (c*g t) t := by
    have hd := (((static_infinity_actual_mode_derivative .axial ell hell (1+t*(x-1))).differentiableAt.hasDerivAt).comp t (hcoord t)).ofReal_comp
    convert hd using 1
    dsimp [c,g]
    push_cast
    ring
  have hg (t : ℝ) (ht : t∈Icc 0 1) : HasDerivAt g (c*f t+w t*f t) t := by
    have hr : 0<1+t*(x-1) := by
      have h := point_mem hZ t
      rw [hpoint t ht] at h
      exact h
    have hQ := exterior_potential_real .axial ell hell (1+t*(x-1)) hr
    have hd := ((static_infinity_actual_mode_ode .axial ell hell (1+t*(x-1))).comp t (hcoord t)).ofReal_comp
    convert hd using 1
    dsimp [c,f,w]
    rw [hpoint t ht,hQ]
    push_cast
    ring
  have hi : q 0=f 0 ∧ p 0=g 0 := by
    simp [q,p,f,g,stateAt_initial,initialState]
  have he := ExteriorMatchingEndpoint.interval_state_unique c hw
    (by norm_num : (0:ℝ)≤1) hq hp hf hg hi
  simpa [q,p,f,g,value,first,state,show 1+1*(x-1)=x by ring] using he

end RWZ.StaticInfinityComplex
