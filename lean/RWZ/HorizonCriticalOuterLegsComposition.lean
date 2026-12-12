import RWZ.HorizonCriticalOuterLegsFree
import RWZ.HorizonFloquetPropagation

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Actual shifted finite flow, not a declared monodromy matrix. -/
theorem horizon_critical_outer_leg_flow_compose
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) {h : ℝ} (hh : 0 < h)
    (α β : ℝ) (s : ℂ) (T : ℝ) (hT : 0 ≤ T) :
    (horizonCriticalOuterLegFlow p ell h (β+α) s T).comp
      (horizonCriticalOuterLegFlow p ell h β s α) =
      horizonCriticalOuterLegFlow p ell h β s (α+T) := by
  apply ContinuousLinearMap.ext
  intro v
  let F := horizonCriticalOuterLegFlow p ell h β s
  let q := fun t => (F (α+t) v).1
  let r := fun t => (F (α+t) v).2
  have hd (t : ℝ) : HasDerivAt (fun u => F (α+u) v)
      (Complex.I*s*(F (α+t) v).2,
        Complex.I*s*(F (α+t) v).1+
          horizonCriticalOuterLegWeight p ell h (β+α) s t*(F (α+t) v).1) t := by
    have he := (horizon_critical_outer_leg_actual_ode p ell hell hh β s v (α+t)).scomp t
      ((hasDerivAt_id t).const_add α)
    simpa only [horizonCriticalOuterLegWeight,add_assoc,one_smul] using he
  have hq (t : ℝ) : HasDerivAt q (Complex.I*s*r t) t := (hd t).fst
  have hr (t : ℝ) : HasDerivAt r
      (Complex.I*s*q t+horizonCriticalOuterLegWeight p ell h (β+α) s t*q t) t := (hd t).snd
  have he := horizon_floquet_propagation_unique (Complex.I*s)
    (horizon_critical_outer_leg_weight_continuous p ell hell hh (β+α) s) hq hr T hT
  simpa only [q,r,F,add_zero,Prod.mk.eta,ContinuousLinearMap.comp_apply,
    horizonCriticalOuterLegFlow] using he

/-- Exact actual period split: first outer leg, critical collar, second
outer leg. The collar is not replaced by free propagation. -/
theorem horizon_critical_outer_legs_actual_period_split
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hδπ : δ ≤ Real.pi) (s : ℂ) :
    horizonMonodromyOperator p ell h s =
      (horizonCriticalOuterLegFlow p ell h (Real.pi+δ) s (Real.pi-δ)).comp
        ((horizonCriticalOuterLegFlow p ell h (Real.pi-δ) s (2*δ)).comp
          (horizonCriticalOuterLegFlow p ell h 0 s (Real.pi-δ))) := by
  have h1 := horizon_critical_outer_leg_flow_compose p ell hell hh
    (Real.pi-δ) 0 s (2*δ) (by linarith)
  have h2 := horizon_critical_outer_leg_flow_compose p ell hell hh
    (Real.pi+δ) 0 s (Real.pi-δ) (by linarith)
  have he1 : Real.pi-δ+2*δ=Real.pi+δ := by ring
  have he2 : Real.pi+δ+(Real.pi-δ)=2*Real.pi := by ring
  simp only [zero_add,he1,he2] at h1 h2
  rw [h1,h2]
  have hw : horizonCriticalOuterLegWeight p ell h 0 s = horizonMonodromyPerturbation p ell h s := by
    funext t
    simp only [horizonCriticalOuterLegWeight,zero_add]
  simp only [horizonMonodromyOperator,horizonCriticalOuterLegFlow,hw]

end RWZ
