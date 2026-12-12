import RWZ.PhysicalIncidenceSmallTransport
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace RWZ.PhysicalIncidenceSmallTransport
open Set Filter Metric GreenKernel
open scoped Topology

/-- Real-axis free flow exp(s*Swap*t), using the frozen explicit columns. -/
noncomputable def free (s : ℂ) (t : ℝ) : RadialState →L[ℂ] RadialState :=
  horizonCriticalOuterLegFree (-Complex.I*s) t

theorem rotate_parameter (s : ℂ) : Complex.I*(-Complex.I*s)=s := by
  linear_combination -s*Complex.I_sq

theorem free_hasDerivAt (s : ℂ) (v : RadialState) (t : ℝ) :
    HasDerivAt (fun u => free s u v) (s*(free s t v).2,s*(free s t v).1) t := by
  simpa only [free,rotate_parameter] using horizon_critical_outer_leg_free_actual_ode (-Complex.I*s) v t

theorem free_initial (s : ℂ) : free s 0 = ContinuousLinearMap.id ℂ RadialState :=
  horizon_critical_outer_leg_free_initial _

theorem free_column (s σ : ℂ) (t : ℝ) (hσ : σ=1 ∨ σ=-1) :
    free s t (1,σ) = (Complex.exp ((σ*s)*(t:ℂ)),σ*Complex.exp ((σ*s)*(t:ℂ))) := by
  simpa only [free,rotate_parameter] using horizon_critical_outer_leg_free_column (-Complex.I*s) σ t hσ

noncomputable def exponential (s : ℂ) (t : ℝ) : RadialState →L[ℂ] RadialState :=
  NormedSpace.exp ℂ ((t:ℂ) • (s • horizonMonodromySwap))

theorem exponential_hasDerivAt (s : ℂ) (v : RadialState) (t : ℝ) :
    HasDerivAt (fun u => exponential s u v)
      (s*(exponential s t v).2,s*(exponential s t v).1) t := by
  have hd := hasDerivAt_exp_smul_const' (s • horizonMonodromySwap) (t:ℂ)
  have he := (ContinuousLinearMap.apply ℂ RadialState v).hasFDerivAt.comp_hasDerivAt (t:ℂ) hd
  have h1 : HasDerivAt (fun z : ℂ => (NormedSpace.exp ℂ (z • (s • horizonMonodromySwap)) v).1)
      (s*(exponential s t v).2) (t:ℂ) := by
    simpa [exponential,ContinuousLinearMap.mul_apply,horizonMonodromySwap] using he.fst
  have h2 : HasDerivAt (fun z : ℂ => (NormedSpace.exp ℂ (z • (s • horizonMonodromySwap)) v).2)
      (s*(exponential s t v).1) (t:ℂ) := by
    simpa [exponential,ContinuousLinearMap.mul_apply,horizonMonodromySwap] using he.snd
  exact h1.comp_ofReal.prodMk h2.comp_ofReal

theorem exponential_initial (s : ℂ) : exponential s 0 = ContinuousLinearMap.id ℂ RadialState := by
  have hz : ((0:ℂ) • (s • horizonMonodromySwap)) = (0 : RadialState →L[ℂ] RadialState) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;> simp [ContinuousLinearMap.smul_apply,smul_eq_mul]
  change NormedSpace.exp ℂ ((0:ℂ) • (s • horizonMonodromySwap)) = _
  rw [hz,NormedSpace.exp_zero]
  rfl

/-- The matrix exponential dictionary is proved from the actual ODE and
initial state of BOTH constructions, not assumed as a propagation identity. -/
theorem free_eq_exponential (s : ℂ) {T : ℝ} (hT : 0 ≤ T) : free s T = exponential s T := by
  apply ContinuousLinearMap.ext
  intro v
  have hf := horizon_floquet_propagation_unique s (continuous_const (y:=(0:ℂ)))
    (fun t => (free_hasDerivAt s v t).fst)
    (fun t => by simpa using (free_hasDerivAt s v t).snd) T hT
  have he := horizon_floquet_propagation_unique s (continuous_const (y:=(0:ℂ)))
    (fun t => (exponential_hasDerivAt s v t).fst)
    (fun t => by simpa using (exponential_hasDerivAt s v t).snd) T hT
  simp only [free_initial,exponential_initial,ContinuousLinearMap.id_apply,Prod.eta] at hf he
  exact hf.symm.trans he

end RWZ.PhysicalIncidenceSmallTransport

#print axioms RWZ.PhysicalIncidenceSmallTransport.free_eq_exponential
