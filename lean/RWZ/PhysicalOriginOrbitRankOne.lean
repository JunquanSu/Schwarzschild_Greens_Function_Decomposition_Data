import RWZ.PhysicalOriginOrbitMonodromy

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual full radial monodromy operator depends only on the actual
regular physical column. The singular-basis gauge cancels exactly. -/
theorem physical_origin_orbit_rank_one (L : ℝ) (ν0 ζ w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (v : RadialState) :
    physicalOriginOrbitPropagator L ζ w0 (2*π) v = v+
      (physicalOriginMonodromyCoefficient L ζ*
        (((physicalOriginOrbitRegularState L ζ w0 0).1*v.2-
          v.1*(physicalOriginOrbitRegularState L ζ w0 0).2)/4)) •
        physicalOriginOrbitRegularState L ζ w0 0 := by
  let F := physicalOriginOrbitRegularState L ζ w0 0
  let S := physicalOriginOrbitSingularState L ζ w0 0
  let a := (v.1*S.2-S.1*v.2)/4
  let b := (F.1*v.2-v.1*F.2)/4
  have h0 : v = a • F+b • S := by
    simpa only [physical_origin_orbit_propagator_initial,ContinuousLinearMap.id_apply] using
      physical_origin_orbit_propagator_basis L ν0 ζ w0 A hA hζ hw v 0
  have hfull := physical_origin_orbit_propagator_basis L ν0 ζ w0 A hA hζ hw v (2*π)
  rw [physical_origin_orbit_regular_full_turn,
    physical_origin_orbit_singular_full_turn L ν0 ζ w0 A hA hζ hw] at hfull
  change physicalOriginOrbitPropagator L ζ w0 (2*π) v =
    a • F+b • (S+physicalOriginMonodromyCoefficient L ζ • F) at hfull
  change physicalOriginOrbitPropagator L ζ w0 (2*π) v = v+
    (physicalOriginMonodromyCoefficient L ζ*b) • F
  rw [hfull]
  apply Prod.ext
  · have hh := congrArg Prod.fst h0
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at hh ⊢
    linear_combination -hh
  · have hh := congrArg Prod.snd h0
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at hh ⊢
    linear_combination -hh

/-- At the actual algebraically special frequency the complete local
ordered circuit operator is the identity, for arbitrary initial state. -/
theorem physical_origin_orbit_exceptional_identity (L : ℝ) (ν0 w0 : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : (L:ℂ)*((L:ℂ)-2)/6 ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L ν0 A) (v : RadialState) :
    physicalOriginOrbitPropagator L ((L:ℂ)*((L:ℂ)-2)/6) w0 (2*π) v = v := by
  rw [physical_origin_orbit_rank_one L ν0 _ w0 A hA hζ hw]
  have hc : physicalOriginMonodromyCoefficient L ((L:ℂ)*((L:ℂ)-2)/6) = 0 := by
    unfold physicalOriginMonodromyCoefficient
    ring
  rw [hc,zero_mul,zero_smul,add_zero]

end RWZ
