import RWZ.PhysicalBesselFirstVariation
import RWZ.PhysicalBesselPotentialRay

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual pole-cleared potential, in the unramified radial coordinate. -/
noncomputable def physicalBesselClearedRadial (L : ℝ) (ρ : ℂ) : ℂ :=
  4*(physicalOriginFactor ρ)^2*((ρ-1)*((L:ℂ)*ρ-3))

theorem physical_bessel_cleared_radial_analytic (L : ℝ) :
    AnalyticAt ℂ (physicalBesselClearedRadial L) 0 := by
  exact (analyticAt_const.mul (physical_origin_factor_analytic_zero.pow 2)).mul
    ((analyticAt_id.sub analyticAt_const).mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const))

theorem physical_bessel_cleared_radial_zero (L : ℝ) : physicalBesselClearedRadial L 0 = 3 := by
  norm_num [physicalBesselClearedRadial,physical_origin_factor_zero]

theorem physical_bessel_cleared_radial_derivative (L : ℝ) :
    HasDerivAt (physicalBesselClearedRadial L) (1-(L:ℂ)) 0 := by
  have hg : HasDerivAt physicalOriginFactor (1/3:ℂ) 0 := by
    simpa only [physical_bessel_factor_first_derivative] using
      physical_origin_factor_analytic_zero.differentiableAt.hasDerivAt
  have hu : HasDerivAt (fun ρ : ℂ => (ρ-1)*((L:ℂ)*ρ-3)) (-((L:ℂ)+3)) 0 := by
    convert ((hasDerivAt_id (0:ℂ)).sub_const 1).mul
      (((hasDerivAt_id (0:ℂ)).const_mul (L:ℂ)).sub_const 3) using 1
    dsimp
    ring
  convert ((hg.pow 2).const_mul 4).mul hu using 1
  norm_num [physical_origin_factor_zero]
  ring

noncomputable def physicalBesselClearedLocal (L : ℝ) (w : ℂ) : ℂ :=
  physicalBesselClearedRadial L (physicalOriginInverse w)

theorem physical_bessel_cleared_local_analytic (L : ℝ) :
    AnalyticAt ℂ (physicalBesselClearedLocal L) 0 := by
  have ha : AnalyticAt ℂ (physicalBesselClearedRadial L) (physicalOriginInverse 0) := by
    simpa only [physical_origin_inverse_zero] using physical_bessel_cleared_radial_analytic L
  exact ha.comp physical_origin_inverse_analytic_zero

theorem physical_bessel_cleared_local_zero (L : ℝ) : physicalBesselClearedLocal L 0 = 3 := by
  rw [physicalBesselClearedLocal,physical_origin_inverse_zero,physical_bessel_cleared_radial_zero]

theorem physical_bessel_cleared_local_derivative (L : ℝ) :
    HasDerivAt (physicalBesselClearedLocal L) (1-(L:ℂ)) 0 := by
  have ho : HasDerivAt (physicalBesselClearedRadial L) (1-(L:ℂ)) (physicalOriginInverse 0) := by
    rw [physical_origin_inverse_zero]
    exact physical_bessel_cleared_radial_derivative L
  have h := ho.comp (0:ℂ)
    physical_origin_inverse_derivative_zero
  simpa only [physical_origin_inverse_zero,mul_one] using h

theorem physical_bessel_actual_cleared_potential (L : ℝ) :
    ∀ᶠ w : ℂ in 𝓝[≠] 0,
      w^4*complexRWPotential L (physicalOriginInverse w) = physicalBesselClearedLocal L w := by
  have hb : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < physicalOriginRadius :=
    continuous_norm.continuousAt.tendsto.eventually
      (eventually_lt_nhds (by simpa only [norm_zero] using physical_origin_radius_pos))
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw0
  have hs := physical_origin_radius_spec w hw
  let ρ := physicalOriginInverse w
  have hρ0 : ρ ≠ 0 := by
    intro hz
    have h := hs.2.2.2
    change physicalOriginUniformizer ρ = w at h
    rw [hz,physical_origin_uniformizer_zero] at h
    exact hw0 h.symm
  have he : w^2 = 2*ρ^2*physicalOriginFactor ρ := by
    have h := physical_origin_uniformizer_square ρ hs.2.1.le
    rw [hs.2.2.2] at h
    rw [show physicalOriginPhase ρ = -ρ^2*physicalOriginFactor ρ by
      linear_combination physical_origin_factor_identity ρ] at h
    linear_combination h
  have hw4 : w^4 = 4*ρ^4*(physicalOriginFactor ρ)^2 := by
    calc
      _ = (w^2)^2 := by ring
      _ = _ := by rw [he]; ring
  rw [hw4]
  unfold complexRWPotential physicalBesselClearedLocal physicalBesselClearedRadial
  change 4*ρ^4*physicalOriginFactor ρ^2*((ρ-1)*((L:ℂ)*ρ-3)/ρ^4) = _
  field_simp [hρ0]
  ring

theorem physical_bessel_actual_first_laurent (L : ℝ) :
    Tendsto (fun w : ℂ => w^3*(complexRWPotential L (physicalOriginInverse w)-3/w^4))
      (𝓝[≠] 0) (𝓝 (1-(L:ℂ))) := by
  have hd := hasDerivAt_iff_tendsto_slope.mp (physical_bessel_cleared_local_derivative L)
  have he : slope (physicalBesselClearedLocal L) 0 =
      (fun w : ℂ => (physicalBesselClearedLocal L w-3)/w) := by
    funext w
    rw [slope_def_field,physical_bessel_cleared_local_zero,sub_zero]
  rw [he] at hd
  apply hd.congr'
  filter_upwards [physical_bessel_actual_cleared_potential L,self_mem_nhdsWithin] with w hw hw0
  rw [←hw]
  have hn : w ≠ 0 := by simpa using hw0
  field_simp
  ring

end RWZ
