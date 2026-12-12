import RWZ.PhysicalOriginOrbitCircle

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual Peano--Baker operator for the physical radial circuit.
It is defined by ordered integrals, independently of the origin basis. -/
noncomputable def physicalOriginOrbitPropagator (L : ℝ) (ν w0 : ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState := propagationSeries (physicalOriginOrbitGenerator L ν w0) t

theorem physical_origin_orbit_propagator_initial (L : ℝ) (ν w0 : ℂ) :
    physicalOriginOrbitPropagator L ν w0 0 = ContinuousLinearMap.id ℂ RadialState :=
  propagation_series_initial _

theorem physical_origin_orbit_propagator_derivative (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (v : RadialState) (t : ℝ) :
    HasDerivAt (fun u => physicalOriginOrbitPropagator L ζ w0 u v)
      (physicalOriginOrbitGenerator L ζ w0 t (physicalOriginOrbitPropagator L ζ w0 t v)) t :=
  propagation_action_derivative (physical_origin_orbit_generator_continuous L ν0 ζ w0 A hA hζ hw) v t

/-- Exact identification of the independently constructed ordered operator
with the actual physical log-radial basis. No connection coefficient or
solution identity is a hypothesis. Both rows are included. -/
theorem physical_origin_orbit_propagator_basis (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (v : RadialState) (t : ℝ) :
    physicalOriginOrbitPropagator L ζ w0 t v =
      ((v.1*(physicalOriginOrbitSingularState L ζ w0 0).2-
          (physicalOriginOrbitSingularState L ζ w0 0).1*v.2)/4) •
        physicalOriginOrbitRegularState L ζ w0 t+
      (((physicalOriginOrbitRegularState L ζ w0 0).1*v.2-
          v.1*(physicalOriginOrbitRegularState L ζ w0 0).2)/4) •
        physicalOriginOrbitSingularState L ζ w0 t := by
  let F := physicalOriginOrbitRegularState L ζ w0
  let S := physicalOriginOrbitSingularState L ζ w0
  let Y := fun u => physicalOriginOrbitPropagator L ζ w0 u v
  let a := fun u => ((Y u).1*(S u).2-(S u).1*(Y u).2)/4
  let b := fun u => ((F u).1*(Y u).2-(Y u).1*(F u).2)/4
  have hY (u : ℝ) := physical_origin_orbit_propagator_derivative L ν0 ζ w0 A hA hζ hw v u
  have hF (u : ℝ) := physical_origin_orbit_regular_state_derivative L ν0 ζ w0 A hA hζ hw u
  have hS (u : ℝ) := physical_origin_orbit_singular_state_derivative L ν0 ζ w0 A hA hζ hw u
  simp only [physical_origin_orbit_generator_apply] at hY hF hS
  have rows {f : ℝ → RadialState} {v : RadialState} {u : ℝ} (h : HasDerivAt f v u) :
      HasDerivAt (fun t => (f t).1) v.1 u ∧ HasDerivAt (fun t => (f t).2) v.2 u := by
    constructor
    · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt u h
    · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt u h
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
  have ha0 : a t = a 0 := is_const_of_deriv_eq_zero (fun u => (ha u).differentiableAt)
    (fun u => (ha u).deriv) t 0
  have hb0 : b t = b 0 := is_const_of_deriv_eq_zero (fun u => (hb u).differentiableAt)
    (fun u => (hb u).deriv) t 0
  have hW : (F t).1*(S t).2-(S t).1*(F t).2 = 4 :=
    physical_origin_orbit_wronskian L ν0 ζ _ A hA hζ
      (by rwa [physical_origin_orbit_argument_norm])
  have hr1 : a t*(F t).1+b t*(S t).1 = (Y t).1 := by
    dsimp only [a,b]
    linear_combination (Y t).1/4*hW
  have hr2 : a t*(F t).2+b t*(S t).2 = (Y t).2 := by
    dsimp only [a,b]
    linear_combination (Y t).2/4*hW
  have hi : Y 0 = v := by simp [Y,physical_origin_orbit_propagator_initial]
  have hiA : a 0 = (v.1*(S 0).2-(S 0).1*v.2)/4 := by dsimp only [a]; rw [hi]
  have hiB : b 0 = ((F 0).1*v.2-v.1*(F 0).2)/4 := by dsimp only [b]; rw [hi]
  change Y t = _
  rw [←hiA,←hiB,←ha0,←hb0]
  apply Prod.ext
  · exact hr1.symm
  · exact hr2.symm

end RWZ
