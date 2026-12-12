import RWZ.PhysicalBesselPotentialInverse

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_inverse_disk : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w‖ < δ →
    AnalyticAt ℂ physicalOriginInverse w ∧ ‖physicalOriginInverse w‖ < 1/8 ∧
    physicalOriginPhase (physicalOriginInverse w) = -w^2/2 ∧
    physicalOriginUniformizer (physicalOriginInverse w) = w := by
  have hc : Tendsto physicalOriginInverse (𝓝 0) (𝓝 0) := by
    simpa only [physical_origin_inverse_zero] using physical_origin_inverse_derivative_zero.continuousAt.tendsto
  have hb : ∀ᶠ w : ℂ in 𝓝 0, ‖physicalOriginInverse w‖ < 1/8 :=
    (continuous_norm.continuousAt.tendsto.comp hc).eventually
      (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1/8))
  have he : ∀ᶠ w : ℂ in 𝓝 0,
      AnalyticAt ℂ physicalOriginInverse w ∧ ‖physicalOriginInverse w‖ < 1/8 ∧
      physicalOriginPhase (physicalOriginInverse w) = -w^2/2 ∧
      physicalOriginUniformizer (physicalOriginInverse w) = w := by
    filter_upwards [physical_origin_inverse_analytic_zero.eventually_analyticAt,hb,
      physical_origin_inverse_phase,physical_origin_inverse_right] with w ha hbw hp hr
    exact ⟨ha,hbw,hp,hr⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ,hδ,fun w hw => h (by simpa only [dist_zero_right] using hw)⟩

noncomputable def physicalOriginRadius : ℝ := Classical.choose physical_origin_inverse_disk

theorem physical_origin_radius_pos : 0 < physicalOriginRadius :=
  (Classical.choose_spec physical_origin_inverse_disk).1

theorem physical_origin_radius_spec (w : ℂ) (hw : ‖w‖ < physicalOriginRadius) :
    AnalyticAt ℂ physicalOriginInverse w ∧ ‖physicalOriginInverse w‖ < 1/8 ∧
    physicalOriginPhase (physicalOriginInverse w) = -w^2/2 ∧
    physicalOriginUniformizer (physicalOriginInverse w) = w :=
  (Classical.choose_spec physical_origin_inverse_disk).2 w hw

/-- Continuous square-root parameter along a ray, including its endpoint zero. -/
noncomputable def physicalOriginRayParameter (ν d : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.log (-2*d/ν)/2)*(Real.sqrt t:ℂ)

theorem physical_origin_ray_parameter_continuous (ν d : ℂ) :
    Continuous (physicalOriginRayParameter ν d) := by
  unfold physicalOriginRayParameter
  fun_prop

theorem physical_origin_ray_parameter_square (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 ≤ t) :
    (physicalOriginRayParameter ν d t)^2 = -2*d*(t:ℂ)/ν := by
  have hd0 : d ≠ 0 := by intro he; simp [he] at hd
  have hn : -2*d/ν ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hd0) hν
  have he : (Complex.exp (Complex.log (-2*d/ν)/2))^2 = -2*d/ν := by
    rw [pow_two,←Complex.exp_add]
    convert Complex.exp_log hn using 1
    congr 1
    ring
  have hs : ((sqrt t:ℂ))^2 = (t:ℂ) := by
    exact_mod_cast sq_sqrt ht
  unfold physicalOriginRayParameter
  rw [mul_pow,he,hs]
  ring

theorem physical_origin_ray_parameter_norm (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 ≤ t) :
    ‖physicalOriginRayParameter ν d t‖^2 = 2*t/‖ν‖ := by
  have h := congrArg norm (physical_origin_ray_parameter_square ν d t hν hd ht)
  simpa only [norm_pow,norm_div,norm_mul,hd,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht,mul_one,norm_neg,Complex.norm_ofNat] using h

theorem physical_origin_ray_parameter_small (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 ≤ t)
    (htop : t < physicalOriginRadius^2*‖ν‖/2) :
    ‖physicalOriginRayParameter ν d t‖ < physicalOriginRadius := by
  have hn := norm_pos_iff.mpr hν
  have hnorm := physical_origin_ray_parameter_norm ν d t hν hd ht
  have hs : ‖physicalOriginRayParameter ν d t‖^2 < physicalOriginRadius^2 := by
    rw [hnorm]
    apply (div_lt_iff₀ hn).2
    linarith
  nlinarith [norm_nonneg (physicalOriginRayParameter ν d t),physical_origin_radius_pos]

noncomputable def physicalOriginRayRho (ν d : ℂ) (t : ℝ) : ℂ :=
  physicalOriginInverse (physicalOriginRayParameter ν d t)

theorem physical_origin_ray_phase (ν d : ℂ) (t : ℝ)
    (hν : ν ≠ 0) (hd : ‖d‖ = 1) (ht : 0 ≤ t)
    (htop : t < physicalOriginRadius^2*‖ν‖/2) :
    ν*physicalOriginPhase (physicalOriginRayRho ν d t) = d*(t:ℂ) := by
  have hspec := physical_origin_radius_spec _ (physical_origin_ray_parameter_small ν d t hν hd ht htop)
  unfold physicalOriginRayRho
  rw [hspec.2.2.1,physical_origin_ray_parameter_square ν d t hν hd ht]
  field_simp
  ring

end RWZ
