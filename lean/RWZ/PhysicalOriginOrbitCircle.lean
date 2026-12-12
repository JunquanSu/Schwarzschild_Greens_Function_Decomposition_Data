import RWZ.PhysicalOriginOrbitState
import RWZ.PhysicalFrobeniusPropagationRadial

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalOriginOrbitArgument (w0 : ℂ) (t : ℝ) : ℂ := w0+I*(t:ℂ)

noncomputable def physicalOriginOrbitRegularState (L : ℝ) (ν w0 : ℂ) (t : ℝ) : RadialState :=
  (physicalOriginRegularLift L ν (physicalOriginOrbitArgument w0 t),
   physicalOriginRegularLiftXState L ν (physicalOriginOrbitArgument w0 t))

noncomputable def physicalOriginOrbitSingularState (L : ℝ) (ν w0 : ℂ) (t : ℝ) : RadialState :=
  (originSingularLogLift L ν (physicalOriginOrbitArgument w0 t),
   originSingularLogLiftXState L ν (physicalOriginOrbitArgument w0 t))

noncomputable def physicalOriginOrbitGenerator (L : ℝ) (ν w0 : ℂ) (t : ℝ) : RadialState →L[ℂ] RadialState :=
  (I*physicalOriginLogSpeed (physicalOriginOrbitArgument w0 t)) •
    (radialFreeState+(ν^2+complexRWPotential L (Complex.exp (physicalOriginOrbitArgument w0 t))) •
      radialPotentialState)

theorem physical_origin_orbit_argument_derivative (w0 : ℂ) (t : ℝ) :
    HasDerivAt (physicalOriginOrbitArgument w0) I t := by
  change HasDerivAt (fun u : ℝ => w0+I*(u:ℂ)) I t
  simpa using
    ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul I).const_add w0

theorem physical_origin_orbit_argument_norm (w0 : ℂ) (t : ℝ) :
    ‖Complex.exp (physicalOriginOrbitArgument w0 t)‖ = ‖Complex.exp w0‖ := by
  simp [physicalOriginOrbitArgument,Complex.norm_exp]

theorem physical_origin_orbit_generator_apply (L : ℝ) (ν w0 : ℂ) (t : ℝ) (v : RadialState) :
    physicalOriginOrbitGenerator L ν w0 t v =
      (I*physicalOriginLogSpeed (physicalOriginOrbitArgument w0 t)*v.2,
       I*physicalOriginLogSpeed (physicalOriginOrbitArgument w0 t)*
        (ν^2+complexRWPotential L (Complex.exp (physicalOriginOrbitArgument w0 t)))*v.1) := by
  simp [physicalOriginOrbitGenerator,radialFreeState,radialPotentialState,mul_assoc]

theorem physical_origin_orbit_generator_continuous (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) :
    Continuous (physicalOriginOrbitGenerator L ζ w0) := by
  have hc : Continuous (fun t => Complex.exp (physicalOriginOrbitArgument w0 t)) := by
    unfold physicalOriginOrbitArgument
    fun_prop
  have h1 (t : ℝ) : Complex.exp (physicalOriginOrbitArgument w0 t)-1 ≠ 0 :=
    (physical_origin_orbit_domain L ν0 ζ _ A hA hζ
      (by rwa [physical_origin_orbit_argument_norm])).2.1
  have hs : Continuous (fun t => I*physicalOriginLogSpeed (physicalOriginOrbitArgument w0 t)) :=
    continuous_const.mul ((hc.pow 2).div (hc.sub continuous_const) h1)
  have hV : Continuous (fun t => complexRWPotential L (Complex.exp (physicalOriginOrbitArgument w0 t))) :=
    ((hc.sub continuous_const).mul ((continuous_const.mul hc).sub continuous_const)).div (hc.pow 4)
      (fun t => pow_ne_zero 4 (Complex.exp_ne_zero _))
  exact hs.smul (continuous_const.add ((continuous_const.add hV).smul continuous_const))

theorem physical_origin_orbit_regular_state_derivative (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (t : ℝ) :
    HasDerivAt (physicalOriginOrbitRegularState L ζ w0)
      (physicalOriginOrbitGenerator L ζ w0 t (physicalOriginOrbitRegularState L ζ w0 t)) t := by
  have ht : ‖Complex.exp (physicalOriginOrbitArgument w0 t)‖ < physicalOriginFrequencyRadius L ν0 A :=
    by rwa [physical_origin_orbit_argument_norm]
  have h0 := (physical_origin_orbit_regular_first L ν0 ζ _ A hA hζ ht).scomp t
    (physical_origin_orbit_argument_derivative w0 t)
  have h1 := (physical_origin_orbit_regular_second L ν0 ζ _ A hA hζ ht).scomp t
    (physical_origin_orbit_argument_derivative w0 t)
  apply (h0.prodMk h1).congr_deriv
  rw [physical_origin_orbit_generator_apply]
  simp only [physicalOriginOrbitRegularState,smul_eq_mul,mul_assoc]

theorem physical_origin_orbit_singular_state_derivative (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (t : ℝ) :
    HasDerivAt (physicalOriginOrbitSingularState L ζ w0)
      (physicalOriginOrbitGenerator L ζ w0 t (physicalOriginOrbitSingularState L ζ w0 t)) t := by
  have ht : ‖Complex.exp (physicalOriginOrbitArgument w0 t)‖ < physicalOriginFrequencyRadius L ν0 A :=
    by rwa [physical_origin_orbit_argument_norm]
  have h0 := (physical_origin_orbit_singular_first L ν0 ζ _ A hA hζ ht).scomp t
    (physical_origin_orbit_argument_derivative w0 t)
  have h1 := (physical_origin_orbit_singular_second L ν0 ζ _ A hA hζ ht).scomp t
    (physical_origin_orbit_argument_derivative w0 t)
  apply (h0.prodMk h1).congr_deriv
  rw [physical_origin_orbit_generator_apply]
  simp only [physicalOriginOrbitSingularState,smul_eq_mul,mul_assoc]

end RWZ
