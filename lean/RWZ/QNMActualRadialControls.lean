import RWZ.QNMActualRadial

namespace RWZ.QNMActualRadial
open Real Complex Set Filter Metric
open scoped Topology

/-- Planted exact zero-potential solution through the SAME real propagator;
both ordinary rows follow from its actual IVP reproduction theorem. -/
theorem control_free_outgoing (s : ℂ) (A X : ℝ) :
    physicalRadialPropagator (fun _=>0) s A X
      (Complex.exp (-s*(A:ℂ)),-s*Complex.exp (-s*(A:ℂ)))=
        (Complex.exp (-s*(X:ℂ)),-s*Complex.exp (-s*(X:ℂ))) := by
  let f := fun x : ℝ => Complex.exp (-s*(x:ℂ))
  have hf (x : ℝ) : HasDerivAt f (-s*f x) x := by
    simpa only [f,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,mul_comm] using
      (((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul (-s)).cexp)
  have hd : deriv f=fun x=>-s*f x := funext (fun x=>(hf x).deriv)
  have hff (x : ℝ) : HasDerivAt (deriv f) ((s^2+((0:ℝ):ℂ))*f x) x := by
    rw [hd]
    convert (hf x).const_mul (-s) using 1
    simp only [Complex.ofReal_zero,zero_add]
    ring
  have he := physical_radial_propagator_reproduces (by fun_prop : Continuous (fun _ : ℝ=>(0:ℝ))) s A
    (fun x=>(hf x).differentiableAt.hasDerivAt) hff X
  simpa only [hd,f] using he

theorem control_free_incoming (s : ℂ) (A X : ℝ) :
    physicalRadialPropagator (fun _=>0) s A X
      (Complex.exp (s*(A:ℂ)),s*Complex.exp (s*(A:ℂ)))=
        (Complex.exp (s*(X:ℂ)),s*Complex.exp (s*(X:ℂ))) := by
  have h := control_free_outgoing (-s) A X
  rw [physical_radial_propagator_even] at h
  simpa only [neg_neg] using h

theorem control_free_wrong_row :
    physicalRadialPropagator (fun _=>0) 1 0 0 (1,-1)≠(1,1) := by
  rw [physical_radial_propagator_initial]
  norm_num [Complex.ext_iff]

theorem control_outgoing_weight (s : ℂ) (X : ℝ) :
    Complex.exp (s*(X:ℂ))*Complex.exp (-s*(X:ℂ))=1 := by
  rw [←Complex.exp_add]
  have hh : s*(X:ℂ)+(-s)*(X:ℂ)=0 := by ring
  rw [hh,Complex.exp_zero]

theorem control_incoming_weight (s : ℂ) (X : ℝ) :
    Complex.exp (s*(X:ℂ))*Complex.exp (s*(X:ℂ))=Complex.exp (2*s*(X:ℂ)) := by
  rw [←Complex.exp_add]
  congr 1
  ring

theorem control_endpoint_not_uniform : Complex.exp ((-2:ℂ)*0)=1 ∧ Complex.exp ((-2:ℂ)*0)≠0 := by simp

theorem control_correct_initial_sign (ell : ℕ) (a R B : ℝ) (s : ℂ) (hs : s≠0) :
    (normalizedState ell a R B s (1/R)).2=-(ExteriorCollar.collarFamily .axial ell a R B 1 s).2 := by
  simp only [normalizedState,actual_initial,seed]
  field_simp <;> ring

theorem control_model_center_plus (R : ℝ) :
    0<(Complex.I*(-(R:ℂ)-Complex.I*(qnmImagOffset:ℂ))).re :=
  (qnm_model_disk_plus_guard (R:=R) (r:=1/32) le_rfl (by simp)).2.1

theorem control_wrong_positive_im_guard (R : ℝ) :
    ¬0≤(ExteriorJost.damping (-(R:ℂ)+Complex.I*(qnmImagOffset:ℂ)) 1).re := by
  have hk := qnm_offset_clearance
  simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]
  linarith

end RWZ.QNMActualRadial
