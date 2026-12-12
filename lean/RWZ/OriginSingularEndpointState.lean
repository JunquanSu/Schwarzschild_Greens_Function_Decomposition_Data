import RWZ.OriginSingularEndpoint

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem origin_singular_x_row_unit (L : ℝ) (ν : ℂ) :
    Tendsto (fun z : ℂ => z^3*originSingularXState L ν z)
      (𝓝[Complex.slitPlane] 0) (𝓝 1) := by
  have hfil : 𝓝[Complex.slitPlane] (0:ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono 0 (fun _ hz => Complex.slitPlane_ne_zero hz)
  have hF := (origin_regular_value_unit L ν).mono_left hfil
  have hX := (origin_regular_x_row_unit L ν).mono_left hfil
  have hS := origin_singular_value_unit L ν
  have h4 : Tendsto (fun _ : ℂ => (4:ℂ)) (𝓝[Complex.slitPlane] 0) (𝓝 4) := tendsto_const_nhds
  have hl := (h4.add (hS.mul hX)).div hF one_ne_zero
  have hval : ((4:ℂ)+1*(-3))/1 = 1 := by norm_num
  change Tendsto (fun z => ((4:ℂ)+(z*originSingularPhysical L ν z)*
    (originRegularXState L ν z/z))/(originRegularPhysical L ν z/z^3))
    (𝓝[Complex.slitPlane] 0) (𝓝 (((4:ℂ)+1*(-3))/1)) at hl
  rw [hval] at hl
  apply hl.congr'
  filter_upwards [(origin_singular_physical_wronskian L ν).filter_mono nhdsWithin_le_nhds,
    hF.eventually_ne one_ne_zero,self_mem_nhdsWithin] with z hw hFn hz
  have h0 := Complex.slitPlane_ne_zero hz
  have hF0 : originRegularPhysical L ν z ≠ 0 := by intro he; simp [he] at hFn
  rw [←hw hz]
  unfold wronskian
  field_simp [h0,hF0]
  ring

theorem origin_singular_radial_row_unit (L : ℝ) (ν : ℂ) :
    Tendsto (fun z : ℂ => z^2*deriv (originSingularPhysical L ν) z)
      (𝓝[Complex.slitPlane] 0) (𝓝 (-1)) := by
  have hi : Tendsto (fun z : ℂ => z-1) (𝓝[Complex.slitPlane] 0) (𝓝 (-1)) := by
    simpa using (tendsto_id.sub_const 1 : Tendsto (fun z : ℂ => z-1) (𝓝 0) _).mono_left nhdsWithin_le_nhds
  have hl := (origin_singular_x_row_unit L ν).div hi (by norm_num : (-1:ℂ)≠0)
  norm_num only [one_div,inv_neg,inv_one] at hl
  apply hl.congr'
  have hn : ∀ᶠ z : ℂ in 𝓝[Complex.slitPlane] 0, z-1 ≠ 0 := by
    exact hi.eventually_ne (by norm_num : (-1:ℂ)≠0)
  filter_upwards [self_mem_nhdsWithin,hn] with z hz hz1
  have h0 := Complex.slitPlane_ne_zero hz
  unfold originSingularXState
  field_simp [h0,hz1]
  ring

end RWZ
