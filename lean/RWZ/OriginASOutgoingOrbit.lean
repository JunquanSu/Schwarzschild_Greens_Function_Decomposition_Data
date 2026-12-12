import RWZ.OriginASOutgoingJet

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originASOutgoingCircleState (ell : ℕ) (w0 : ℂ) (t : ℝ) : RadialState :=
  originASOutgoingInitialState ell (physicalOriginOrbitArgument w0 t)

theorem origin_as_outgoing_gamma_dictionary (L : ℝ) :
    (darbouxGamma L:ℂ)=originASGamma L := by
  simp only [darbouxGamma,originASGamma,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_ofNat]

theorem origin_as_outgoing_circle_initial (ell : ℕ) (w0 : ℂ) :
    originASOutgoingCircleState ell w0 0=originASOutgoingInitialState ell w0 := by
  simp only [originASOutgoingCircleState,physicalOriginOrbitArgument,Complex.ofReal_zero,mul_zero,add_zero]

/-- The actual selected-AS meromorphic field solves the SAME original
log-radial circuit state equation, BOTH ordinary D_X rows. -/
theorem origin_as_outgoing_circle_state_derivative (ell : ℕ) (hell : 2≤ell) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖<physicalOriginFrequencyRadius (multipoleL ell)
      (originASGamma (multipoleL ell)) 0) (t : ℝ) :
    HasDerivAt (originASOutgoingCircleState ell w0)
      (physicalOriginOrbitGenerator (multipoleL ell) (originASGamma (multipoleL ell)) w0 t
        (originASOutgoingCircleState ell w0 t)) t := by
  let ρ := Complex.exp (physicalOriginOrbitArgument w0 t)
  have h0 : ρ≠0 := Complex.exp_ne_zero _
  have hr : ‖ρ‖<physicalOriginFrequencyRadius (multipoleL ell) (originASGamma (multipoleL ell)) 0 := by
    rwa [physical_origin_orbit_argument_norm]
  have h1 : ρ≠1 := sub_ne_zero.mp
    (physical_origin_orbit_domain (multipoleL ell) (originASGamma (multipoleL ell))
      (originASGamma (multipoleL ell)) (physicalOriginOrbitArgument w0 t) 0 (by norm_num)
      (by simp [mem_closedBall]) hr).2.1
  have he := (Complex.hasDerivAt_exp (physicalOriginOrbitArgument w0 t)).scomp t
    (physical_origin_orbit_argument_derivative w0 t)
  have h := origin_as_outgoing_radial_state ell hell h0 h1
  have hq := h.1.scomp t he
  have hp := h.2.scomp t he
  apply (hq.prodMk hp).congr_deriv
  rw [physical_origin_orbit_generator_apply,←origin_as_outgoing_gamma_dictionary]
  apply Prod.ext
  · dsimp [originASOutgoingCircleState,originASOutgoingInitialState,physicalOriginLogSpeed,ρ]
    field_simp [sub_ne_zero.mpr h1]
    ring
  · dsimp [originASOutgoingCircleState,originASOutgoingInitialState,physicalOriginLogSpeed,ρ]
    field_simp [sub_ne_zero.mpr h1]
    ring

/-- Actual ordered Peano propagation reproduces BOTH state rows of the
selected-AS radial germ at every point of the full circle, not only at its
return. The germ is not defined by a prescribed monodromy conclusion. -/
theorem origin_as_outgoing_orbit_reproduction (ell : ℕ) (hell : 2≤ell) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖<physicalOriginFrequencyRadius (multipoleL ell)
      (originASGamma (multipoleL ell)) 0) (t : ℝ) :
    physicalOriginOrbitPropagator (multipoleL ell) (originASGamma (multipoleL ell)) w0 t
      (originASOutgoingInitialState ell w0)=originASOutgoingCircleState ell w0 t := by
  let L := multipoleL ell
  let γ := originASGamma L
  let F := physicalOriginOrbitRegularState L γ w0
  let S := physicalOriginOrbitSingularState L γ w0
  let Y := originASOutgoingCircleState ell w0
  let a := fun u => ((Y u).1*(S u).2-(S u).1*(Y u).2)/4
  let b := fun u => ((F u).1*(Y u).2-(Y u).1*(F u).2)/4
  have hY (u : ℝ) := origin_as_outgoing_circle_state_derivative ell hell w0 hw u
  have hF (u : ℝ) := physical_origin_orbit_regular_state_derivative L γ γ w0 0
    (by norm_num) (by simp [mem_closedBall]) hw u
  have hS (u : ℝ) := physical_origin_orbit_singular_state_derivative L γ γ w0 0
    (by norm_num) (by simp [mem_closedBall]) hw u
  simp only [physical_origin_orbit_generator_apply] at hY hF hS
  have rows {f : ℝ→RadialState} {v : RadialState} {u : ℝ} (h : HasDerivAt f v u) :
      HasDerivAt (fun t => (f t).1) v.1 u ∧ HasDerivAt (fun t => (f t).2) v.2 u :=
    ⟨h.fst,h.snd⟩
  have ha (u : ℝ) : HasDerivAt a 0 u := by
    have hd := (((rows (hY u)).1.mul (rows (hS u)).2).sub
      ((rows (hS u)).1.mul (rows (hY u)).2)).div_const 4
    apply hd.congr_deriv
    ring
  have hb (u : ℝ) : HasDerivAt b 0 u := by
    have hd := (((rows (hF u)).1.mul (rows (hY u)).2).sub
      ((rows (hY u)).1.mul (rows (hF u)).2)).div_const 4
    apply hd.congr_deriv
    ring
  have ha0 : a t=a 0 := is_const_of_deriv_eq_zero (fun u => (ha u).differentiableAt)
    (fun u => (ha u).deriv) t 0
  have hb0 : b t=b 0 := is_const_of_deriv_eq_zero (fun u => (hb u).differentiableAt)
    (fun u => (hb u).deriv) t 0
  have hW : (F t).1*(S t).2-(S t).1*(F t).2=4 :=
    physical_origin_orbit_wronskian L γ γ _ 0 (by norm_num) (by simp [mem_closedBall])
      (by rwa [physical_origin_orbit_argument_norm])
  have hr1 : a t*(F t).1+b t*(S t).1=(Y t).1 := by
    dsimp only [a,b]
    linear_combination (Y t).1/4*hW
  have hr2 : a t*(F t).2+b t*(S t).2=(Y t).2 := by
    dsimp only [a,b]
    linear_combination (Y t).2/4*hW
  have hi : Y 0=originASOutgoingInitialState ell w0 := origin_as_outgoing_circle_initial ell w0
  have hP := physical_origin_orbit_propagator_basis L γ γ w0 0
    (by norm_num) (by simp [mem_closedBall]) hw (originASOutgoingInitialState ell w0) t
  have hiA : a 0=((originASOutgoingInitialState ell w0).1*(S 0).2-
      (S 0).1*(originASOutgoingInitialState ell w0).2)/4 := by dsimp only [a]; rw [hi]
  have hiB : b 0=((F 0).1*(originASOutgoingInitialState ell w0).2-
      (originASOutgoingInitialState ell w0).1*(F 0).2)/4 := by dsimp only [b]; rw [hi]
  change physicalOriginOrbitPropagator L γ w0 t (originASOutgoingInitialState ell w0)=Y t
  rw [hP,←hiA,←hiB,←ha0,←hb0]
  exact Prod.ext hr1 hr2

end RWZ
