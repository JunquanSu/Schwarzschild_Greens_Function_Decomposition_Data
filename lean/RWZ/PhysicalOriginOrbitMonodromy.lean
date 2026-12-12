import RWZ.PhysicalOriginOrbitPropagation

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalOriginMonodromyCoefficient (L : ℝ) (ν : ℂ) : ℂ :=
  (π:ℂ)*I/2*(ν^2-((L:ℂ)*((L:ℂ)-2)/6)^2)

theorem physical_origin_orbit_singular_x_deck (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    originSingularLogLiftXState L ζ (w+2*π*I) = originSingularLogLiftXState L ζ w+
      physicalOriginMonodromyCoefficient L ζ*physicalOriginRegularLiftXState L ζ w := by
  have hL := (physical_origin_orbit_singular_analytic L ν0 ζ w A hA hζ hw).differentiableAt.hasDerivAt
  have hF := (physical_origin_orbit_regular_analytic L ν0 ζ w A hA hζ hw).differentiableAt.hasDerivAt
  have hid : (fun v => originSingularLogLift L ζ (v+2*π*I)) =
      (fun v => originSingularLogLift L ζ v+
        physicalOriginMonodromyCoefficient L ζ*physicalOriginRegularLift L ζ v) :=
    funext (origin_singular_lift_full_turn L ζ)
  have hd := hL.add (hF.const_mul (physicalOriginMonodromyCoefficient L ζ))
  rw [←hid] at hd
  have hd' := hd.deriv
  rw [deriv_comp_add_const] at hd'
  have he : Complex.exp (w+2*π*I) = Complex.exp w := by
    rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  unfold originSingularLogLiftXState
  rw [he,hd',(physical_origin_orbit_regular_first L ν0 ζ w A hA hζ hw).deriv]
  unfold physicalOriginLogSpeed
  field_simp [Complex.exp_ne_zero w,(physical_origin_orbit_domain L ν0 ζ w A hA hζ hw).2.1]
  ring

theorem physical_origin_orbit_regular_full_turn (L : ℝ) (ν w0 : ℂ) :
    physicalOriginOrbitRegularState L ν w0 (2*π) = physicalOriginOrbitRegularState L ν w0 0 := by
  have hp : physicalOriginOrbitArgument w0 (2*π) = w0+2*π*I := by
    unfold physicalOriginOrbitArgument
    push_cast
    ring
  have he : Complex.exp (w0+2*π*I) = Complex.exp w0 := by
    rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  unfold physicalOriginOrbitRegularState
  rw [hp]
  simp only [physicalOriginRegularLift,physicalOriginRegularLiftXState,he,
    physicalOriginOrbitArgument,Complex.ofReal_zero,mul_zero,add_zero]

theorem physical_origin_orbit_singular_full_turn (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) :
    physicalOriginOrbitSingularState L ζ w0 (2*π) = physicalOriginOrbitSingularState L ζ w0 0+
      physicalOriginMonodromyCoefficient L ζ • physicalOriginOrbitRegularState L ζ w0 0 := by
  have hp : physicalOriginOrbitArgument w0 (2*π) = w0+2*π*I := by
    unfold physicalOriginOrbitArgument
    push_cast
    ring
  unfold physicalOriginOrbitSingularState physicalOriginOrbitRegularState
  rw [hp]
  simp only [physicalOriginOrbitArgument,Complex.ofReal_zero,mul_zero,add_zero]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    exact origin_singular_lift_full_turn L ζ w0
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    exact physical_origin_orbit_singular_x_deck L ν0 ζ w0 A hA hζ hw

theorem physical_origin_orbit_propagator_regular (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (t : ℝ) :
    physicalOriginOrbitPropagator L ζ w0 t (physicalOriginOrbitRegularState L ζ w0 0) =
      physicalOriginOrbitRegularState L ζ w0 t := by
  rw [physical_origin_orbit_propagator_basis L ν0 ζ w0 A hA hζ hw]
  have hW : (physicalOriginOrbitRegularState L ζ w0 0).1*(physicalOriginOrbitSingularState L ζ w0 0).2-
      (physicalOriginOrbitSingularState L ζ w0 0).1*(physicalOriginOrbitRegularState L ζ w0 0).2 = 4 :=
    physical_origin_orbit_wronskian L ν0 ζ _ A hA hζ
      (by rwa [physical_origin_orbit_argument_norm])
  rw [hW]
  simp

theorem physical_origin_orbit_propagator_singular (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (t : ℝ) :
    physicalOriginOrbitPropagator L ζ w0 t (physicalOriginOrbitSingularState L ζ w0 0) =
      physicalOriginOrbitSingularState L ζ w0 t := by
  rw [physical_origin_orbit_propagator_basis L ν0 ζ w0 A hA hζ hw]
  have hW : (physicalOriginOrbitRegularState L ζ w0 0).1*(physicalOriginOrbitSingularState L ζ w0 0).2-
      (physicalOriginOrbitSingularState L ζ w0 0).1*(physicalOriginOrbitRegularState L ζ w0 0).2 = 4 :=
    physical_origin_orbit_wronskian L ν0 ζ _ A hA hζ
      (by rwa [physical_origin_orbit_argument_norm])
  rw [hW]
  simp

/-- Actual ordered ODE propagation through a positive full RADIAL turn
has coordinate matrix [[1,C],[0,1]], C=(pi i/2)(nu^2-gamma^2). Both
ordinary physical state rows are included; no principal-log reset occurs. -/
theorem physical_origin_orbit_actual_monodromy (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (a b : ℂ) :
    physicalOriginOrbitPropagator L ζ w0 (2*π)
      (a • physicalOriginOrbitRegularState L ζ w0 0+b • physicalOriginOrbitSingularState L ζ w0 0) =
      (a+physicalOriginMonodromyCoefficient L ζ*b) • physicalOriginOrbitRegularState L ζ w0 0+
        b • physicalOriginOrbitSingularState L ζ w0 0 := by
  rw [map_add,map_smul,map_smul,
    physical_origin_orbit_propagator_regular L ν0 ζ w0 A hA hζ hw,
    physical_origin_orbit_propagator_singular L ν0 ζ w0 A hA hζ hw,
    physical_origin_orbit_regular_full_turn,
    physical_origin_orbit_singular_full_turn L ν0 ζ w0 A hA hζ hw]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    ring
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

end RWZ
