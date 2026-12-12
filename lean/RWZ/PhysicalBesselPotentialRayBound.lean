import RWZ.PhysicalBesselPotentialRay

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_ray_rho_small (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 < t)
    (htop : t < physicalOriginRadius^2*‖ν‖/2) :
    ‖physicalOriginRayRho ν d t‖ < 1/8 ∧ physicalOriginRayRho ν d t ≠ 0 := by
  have hspec := physical_origin_radius_spec _
    (physical_origin_ray_parameter_small ν d t hν hd ht.le htop)
  refine ⟨hspec.2.1,?_⟩
  have hp := physical_origin_ray_phase ν d t hν hd ht.le htop
  intro he
  rw [he,physical_origin_phase_zero,mul_zero] at hp
  have hd0 : d ≠ 0 := by intro he; simp [he] at hd
  exact mul_ne_zero hd0 (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hp.symm

theorem physical_origin_ray_rho_continuousAt (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 < t)
    (htop : t < physicalOriginRadius^2*‖ν‖/2) :
    ContinuousAt (physicalOriginRayRho ν d) t := by
  have ha := (physical_origin_radius_spec _
    (physical_origin_ray_parameter_small ν d t hν hd ht.le htop)).1
  exact ha.differentiableAt.continuousAt.comp
    (physical_origin_ray_parameter_continuous ν d).continuousAt

/-- The actual coefficient in the real ray parameter equation; the d^2
factor is the chain-rule Jacobian, not a change of normalization. -/
noncomputable def physicalBesselRayPerturbation (L : ℝ) (ν d : ℂ) (t : ℝ) : ℂ :=
  d^2*physicalBesselPerturbation L ν (physicalOriginRayRho ν d t)

theorem physical_bessel_ray_perturbation_bound (L : ℝ) (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 < t)
    (htop : t < physicalOriginRadius^2*‖ν‖/2) :
    ‖physicalBesselRayPerturbation L ν d t‖ ≤
      ((|L+3|+|L|+60)/sqrt ‖ν‖)/(t*sqrt t) := by
  have hr := physical_origin_ray_rho_small ν d t hν hd ht htop
  have hb := physical_bessel_perturbation_bound L ν _ hν hr.1.le hr.2
  have hnorm : ‖ν*physicalOriginPhase (physicalOriginRayRho ν d t)‖ = t := by
    rw [physical_origin_ray_phase ν d t hν hd ht.le htop,norm_mul,hd,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,one_mul]
  rw [hnorm] at hb
  simpa only [physicalBesselRayPerturbation,norm_mul,norm_pow,hd,one_pow,one_mul,
    div_div,←mul_assoc] using hb

theorem physical_bessel_ray_perturbation_continuousOn (L : ℝ) (ν d : ℂ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) :
    ContinuousOn (physicalBesselRayPerturbation L ν d)
      (Ioo 0 (physicalOriginRadius^2*‖ν‖/2)) := by
  intro t ht
  have hr := physical_origin_ray_rho_small ν d t hν hd ht.1 ht.2
  have hc := physical_origin_ray_rho_continuousAt ν d t hν hd ht.1 ht.2
  have hp : ContinuousAt (fun t => physicalOriginPhase (physicalOriginRayRho ν d t)) t :=
    ((physical_origin_phase_analytic _ (by linarith [hr.1])).differentiableAt.continuousAt).comp hc
  have hh := physical_origin_phase_ne_zero _ hr.1.le hr.2
  apply ContinuousAt.continuousWithinAt
  unfold physicalBesselRayPerturbation physicalBesselPerturbation complexRWPotential
  exact continuousAt_const.mul (((((hc.sub continuousAt_const).mul
    ((continuousAt_const.mul hc).sub continuousAt_const)).div
      (hc.pow 4) (pow_ne_zero _ hr.2)).div_const _).sub
        (continuousAt_const.div ((continuousAt_const.mul hp).pow 2)
          (pow_ne_zero _ (mul_ne_zero hν hh))))

end RWZ
