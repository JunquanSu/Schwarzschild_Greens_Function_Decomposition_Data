import RWZ.QNMActualHorizon

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter Metric
open scoped Topology

/-- Planted zero-potential propagation with arbitrary two free coefficients,
using the same actual raw-state IVP propagator, not a target-defined map. -/
theorem control_free_exact (s : ℂ) (c : RadialState) (A X : ℝ) :
    physicalRadialPropagator (fun _=>0) s A X
      ((horizonPeriodLeadingFrame s (A:ℂ) c).1,
        s*(horizonPeriodLeadingFrame s (A:ℂ) c).2)=
      ((horizonPeriodLeadingFrame s (X:ℂ) c).1,
        s*(horizonPeriodLeadingFrame s (X:ℂ) c).2) := by
  let ep := fun x : ℝ=>Complex.exp (s*(x:ℂ))
  let em := fun x : ℝ=>Complex.exp (-s*(x:ℂ))
  have hp (x : ℝ) : HasDerivAt ep (s*ep x) x := by
    simpa only [ep,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,mul_comm] using
      (((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul s).cexp)
  have hm (x : ℝ) : HasDerivAt em (-s*em x) x := by
    simpa only [em,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,mul_comm] using
      (((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul (-s)).cexp)
  let f := fun x=>ep x*c.1+em x*c.2
  let g := fun x=>s*(ep x*c.1-em x*c.2)
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((hp x).mul_const c.1).add ((hm x).mul_const c.2) using 1
    dsimp [f,g]
    ring
  have hg (x : ℝ) : HasDerivAt g ((s^2+((0:ℝ):ℂ))*f x) x := by
    convert (((hp x).mul_const c.1).sub ((hm x).mul_const c.2)).const_mul s using 1
    simp only [f,Complex.ofReal_zero,add_zero]
    ring
  have hd : deriv f=g := funext (fun x=>(hf x).deriv)
  have he := physical_radial_propagator_reproduces (by fun_prop : Continuous (fun _ : ℝ=>(0:ℝ)))
    s A (fun x=>(hf x).differentiableAt.hasDerivAt) (by rw [hd]; exact hg) X
  simpa only [hd,f,g,ep,em,horizon_period_leading_frame_apply] using he

/-- Reflection changes the derivative row AND swaps the free coefficients. -/
theorem control_reflected_frame (s : ℂ) (X : ℝ) (c : RadialState) :
    horizonCriticalTransferJ (horizonPeriodLeadingFrame s (X:ℂ) c)=
      horizonPeriodLeadingFrame s ((-X:ℝ):ℂ) (c.2,c.1) := by
  simp only [horizon_period_leading_frame_apply,horizon_critical_transfer_J_apply,
    Complex.ofReal_neg,mul_neg,neg_mul,neg_neg]
  apply Prod.ext <;> dsimp only <;> ring

theorem control_reflection_wrong_row :
    horizonCriticalTransferJ ((1,2):RadialState)≠((1,2):RadialState) := by
  norm_num [horizon_critical_transfer_J_apply,Prod.ext_iff,Complex.ext_iff]

theorem control_unswapped_coefficients :
    horizonCriticalTransferJ (horizonPeriodLeadingFrame 1 0 (2,3))≠
      horizonPeriodLeadingFrame 1 0 (2,3) := by
  norm_num [horizon_critical_transfer_J_apply,horizon_period_leading_frame_apply,Prod.ext_iff,Complex.ext_iff]

theorem control_lattice_targets : incomingTarget 0=0 ∧ outgoingTarget 0=2*Complex.I := by
  simp [incomingTarget,outgoingTarget,horizonPeriodLeadingMu]

theorem control_zero_assigned_lattice_rejected :
    ((incomingTarget 0,outgoingTarget 0):RadialState)≠0 := by
  rw [control_lattice_targets.1,control_lattice_targets.2]
  norm_num [Prod.ext_iff,Complex.ext_iff]

theorem control_frequency_dictionary (s : ℂ) : -Complex.I*(Complex.I*s)=s := by
  calc
    _ = -(Complex.I*Complex.I)*s := by ring
    _ = s := by simp

theorem control_wrong_outgoing_row : ((1,-1):RadialState)≠((1,1):RadialState) := by
  norm_num [Prod.ext_iff,Complex.ext_iff]

/-- Exact positive suppressed mode at X=0 is not small with frequency.
This is why the actual fixed-observer theorem excludes X=0. -/
theorem control_observer_zero :
    Complex.exp ((-2:ℂ)*0)=1 ∧ Complex.exp ((-2:ℂ)*0)≠0 := by simp

end RWZ.QNMActualHorizon
