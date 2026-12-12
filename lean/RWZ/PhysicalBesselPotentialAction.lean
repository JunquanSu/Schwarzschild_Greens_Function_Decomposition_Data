import RWZ.PhysicalBesselPotentialRayBound
import RWZ.BesselMatchAction

namespace RWZ
open Real Complex Set Filter Metric MeasureTheory
open scoped Topology

/-- Exact physical equation coefficient after the ray pullback. -/
theorem physical_bessel_actual_ray_coefficient (upper : Bool) (L : ℝ) (ν : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (ht : 0 < t) (htop : t < physicalOriginRadius^2*‖ν‖/2) :
    (besselBoundsDirection upper)^2*
        (1+complexRWPotential L (physicalOriginRayRho ν (besselBoundsDirection upper) t)/ν^2) =
      besselMatchComparisonCoefficient t+
        physicalBesselRayPerturbation L ν (besselBoundsDirection upper) t := by
  have hp := physical_origin_ray_phase ν (besselBoundsDirection upper) t hν
    (bessel_bounds_direction_norm upper) ht.le htop
  have he : (3/4:ℂ)/(ν*physicalOriginPhase (physicalOriginRayRho ν (besselBoundsDirection upper) t))^2 =
      3/(4*(besselBoundsDirection upper*(t:ℂ))^2) := by
    rw [hp]
    ring
  unfold physicalBesselRayPerturbation physicalBesselPerturbation
  rw [he,←bessel_match_comparison_coefficient upper ht]
  ring

theorem physical_bessel_ray_perturbation_measurable (L : ℝ) (ν d : ℂ) (S : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (hS : S < physicalOriginRadius^2*‖ν‖/2) :
    AEStronglyMeasurable (physicalBesselRayPerturbation L ν d) (volume.restrict (Ioc 0 S)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
  apply (physical_bessel_ray_perturbation_continuousOn L ν d hν hd).mono
  intro t ht
  exact ⟨ht.1,ht.2.trans_lt hS⟩

/-- Actual RW forcing on both rays discharges the Bessel action's q-bound
and measurability premises, on an expanding physical local interval. -/
theorem physical_bessel_actual_action_bound (first upper : Bool) (L : ℝ) (ν : ℂ)
    (hν : ν ≠ 0) (S Y : ℝ) (hS0 : 0 < S)
    (hS : S < physicalOriginRadius^2*‖ν‖/2) (hY : 0 ≤ Y) (f : ℝ → ℂ)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 S)))
    (hf : ∀ t ∈ Ioc 0 S, ‖f t‖ ≤ Y*besselMatchWeight false t) :
    IntegrableOn (fun t => besselMatchPathRow first upper S t*
      physicalBesselRayPerturbation L ν (besselBoundsDirection upper) t*f t) (Ioc 0 S) ∧
    ‖besselMatchActionRow first upper
      (physicalBesselRayPerturbation L ν (besselBoundsDirection upper)) f S‖ ≤
      4*((|L+3|+|L|+60)/sqrt ‖ν‖)*Y*besselMatchColumnConstant^2*besselMatchWeight first S := by
  apply bessel_match_actual_action_integrable_bound first upper hS0
    (div_nonneg (by positivity) (sqrt_nonneg _)) hY _ f
    (physical_bessel_ray_perturbation_measurable L ν _ S hν (bessel_bounds_direction_norm upper) hS)
    hfmeas _ hf
  intro t ht
  exact physical_bessel_ray_perturbation_bound L ν _ t hν
    (bessel_bounds_direction_norm upper) ht.1 (ht.2.trans_lt hS)

theorem physical_bessel_rw_ell_two_action_bound (first upper : Bool) (ν : ℂ)
    (hν : ν ≠ 0) (S Y : ℝ) (hS0 : 0 < S)
    (hS : S < physicalOriginRadius^2*‖ν‖/2) (hY : 0 ≤ Y) (f : ℝ → ℂ)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 S)))
    (hf : ∀ t ∈ Ioc 0 S, ‖f t‖ ≤ Y*besselMatchWeight false t) :
    ‖besselMatchActionRow first upper
      (physicalBesselRayPerturbation 6 ν (besselBoundsDirection upper)) f S‖ ≤
      300/sqrt ‖ν‖*Y*besselMatchColumnConstant^2*besselMatchWeight first S := by
  have h := (physical_bessel_actual_action_bound first upper 6 ν hν S Y hS0 hS hY f hfmeas hf).2
  norm_num at h
  convert h using 1
  ring

end RWZ
