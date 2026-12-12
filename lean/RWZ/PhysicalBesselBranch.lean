import RWZ.PhysicalBesselPotentialInverse

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_inverse_slope :
    Tendsto (fun w : ℂ => physicalOriginInverse w/w) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.mp physical_origin_inverse_derivative_zero
  have he : slope physicalOriginInverse 0 = fun w : ℂ => physicalOriginInverse w/w := by
    funext w
    rw [slope_def_field,physical_origin_inverse_zero,sub_zero,sub_zero]
  rwa [he] at h

theorem physical_bessel_inverse_linear_error :
    ∀ᶠ w : ℂ in 𝓝 0, ‖physicalOriginInverse w-w‖ ≤ ‖w‖/8 := by
  have he : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖physicalOriginInverse w/w-1‖ < 1/8 := by
    exact (tendsto_iff_norm_sub_tendsto_zero.mp physical_bessel_inverse_slope).eventually
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8))
  have hh := eventually_nhdsWithin_iff.1 he
  filter_upwards [hh] with w hw
  by_cases h0 : w=0
  · simp [h0,physical_origin_inverse_zero]
  · have h := hw (by simpa using h0)
    have hid : physicalOriginInverse w/w-1 = (physicalOriginInverse w-w)/w := by
      field_simp
    rw [hid,norm_div] at h
    have hn := norm_pos_iff.mpr h0
    have hb := (div_lt_iff₀ hn).mp h
    linarith

/-- Small forward cone plus a proved slope error puts the actual inverse
inside the closed Lambert uniqueness disk. -/
theorem physical_bessel_branch_disk_geometry (ρ w : ℂ) (hw : ‖w‖ ≤ 1/4)
    (hc : ‖w‖/2 ≤ w.re) (he : ‖ρ-w‖ ≤ ‖w‖/8) : ‖1-ρ‖ ≤ 1 := by
  have hn : ‖ρ‖ ≤ 9*‖w‖/8 := by
    have h' : ‖ρ‖ ≤ ‖ρ-w‖+‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ρ-w) w
    linarith
  have hr : 3*‖w‖/8 ≤ ρ.re := by
    have h := Complex.re_le_norm (w-ρ)
    rw [sub_re,norm_sub_rev] at h
    linarith
  have hs : ‖ρ‖^2 ≤ 2*ρ.re := by
    have hsq : ‖ρ‖^2 ≤ (9*‖w‖/8)^2 := by nlinarith [norm_nonneg ρ,norm_nonneg w]
    have hw2 : ‖w‖^2 ≤ ‖w‖/4 := by nlinarith [norm_nonneg w]
    nlinarith
  have hid : ‖1-ρ‖^2 = 1-2*ρ.re+‖ρ‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,sub_re,one_re,sub_im,one_im]
    ring
  have hsq : ‖1-ρ‖^2 ≤ 1 := by rw [hid]; linarith
  nlinarith [norm_nonneg (1-ρ)]

theorem physical_bessel_phase_exponential (ρ : ℂ) (hρ : ‖ρ‖ < 1) :
    (1-ρ)*Complex.exp ρ = Complex.exp (physicalOriginPhase ρ) := by
  have hn : 1-ρ ≠ 0 := by
    intro he
    have h : ρ=1 := by linear_combination -he
    simp [h] at hρ
  rw [physicalOriginPhase,Complex.exp_add,Complex.exp_log hn]
  ring

theorem physical_bessel_branch_identification : ∃ η : ℝ, 0 < η ∧
    ∀ w : ℂ, ‖w‖ < η → ‖w‖/2 ≤ w.re → 0 ≤ (w^2).re →
      physicalOriginInverse w = closedComplexRho (Complex.exp (-w^2/2)) := by
  have hc : Tendsto physicalOriginInverse (𝓝 0) (𝓝 0) := by
    simpa only [physical_origin_inverse_zero] using physical_origin_inverse_derivative_zero.continuousAt.tendsto
  have hb : ∀ᶠ w : ℂ in 𝓝 0, ‖physicalOriginInverse w‖ < 1 :=
    (continuous_norm.continuousAt.tendsto.comp hc).eventually
      (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1))
  have hw : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1/4 :=
    continuous_norm.continuousAt.tendsto.eventually
      (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1/4))
  have he : ∀ᶠ w : ℂ in 𝓝 0, ‖physicalOriginInverse w-w‖ ≤ ‖w‖/8 ∧
      ‖physicalOriginInverse w‖ < 1 ∧ ‖w‖ < 1/4 ∧
      physicalOriginPhase (physicalOriginInverse w) = -w^2/2 := by
    filter_upwards [physical_bessel_inverse_linear_error,hb,hw,physical_origin_inverse_phase]
      with w hew hbw hww hpw
    exact ⟨hew,hbw,hww,hpw⟩
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨η,hη,?_⟩
  intro w hsmall hcone hre
  have hs := h (by simpa only [dist_zero_right] using hsmall)
  let ρ := physicalOriginInverse w
  let z := Complex.exp (-w^2/2)
  have hρ : ‖1-ρ‖ ≤ 1 := physical_bessel_branch_disk_geometry ρ w hs.2.2.1.le hcone hs.1
  have hz : ‖z‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.2
    simp only [neg_div,neg_re,Complex.div_ofNat_re]
    linarith
  have hforward : (1-ρ)*Complex.exp ρ = z := by
    rw [physical_bessel_phase_exponential ρ hs.2.1,hs.2.2.2]
  have ht : 1-ρ = z*Complex.exp ((1-ρ)-1) := by
    rw [←hforward]
    have heq : (1-ρ)-1 = -ρ := by ring
    rw [heq,mul_assoc,←Complex.exp_add]
    simp
  have hroot := lambert_closed_root_unique hz hρ (closed_lambert_spec z hz).1 ht
    (closed_lambert_spec z hz).2
  change ρ = 1-closedLambertT z
  linear_combination -hroot

end RWZ
