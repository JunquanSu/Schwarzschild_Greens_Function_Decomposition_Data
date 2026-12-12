import RWZ.SpectralContourRemovalPhysical

namespace RWZ.SpectralContourRemoval
open Set Filter Metric Complex
open scoped Topology

/-- Raw assigned center after a correct punctured subtraction. Filling
the limiting value is necessary even though every punctured value is1. -/
noncomputable def rawResidual (z : ℂ) : ℂ := if z=0 then 0 else 1

theorem raw_residual_punctured_limit :
    Tendsto rawResidual (𝓝[≠] (0:ℂ)) (𝓝 (1:ℂ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z≠0 at hz
  simp only [rawResidual,if_neg hz]

theorem raw_residual_not_analytic : ¬AnalyticAt ℂ rawResidual (0:ℂ) := by
  intro h
  have h0 : Tendsto rawResidual (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa [rawResidual] using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  have hf := tendsto_nhds_unique raw_residual_punctured_limit h0
  norm_num at hf

/-- Adding rather than subtracting the principal part leaves a pole.
This is a planted exact failure of the global residual inference. -/
noncomputable def wrongSignResidual (z : ℂ) : ℂ := 2/z+1

theorem wrong_sign_scaled_limit :
    Tendsto (fun z : ℂ=>z*wrongSignResidual z) (𝓝[≠] (0:ℂ)) (𝓝 (2:ℂ)) := by
  have h : Tendsto (fun z : ℂ=>2+z) (𝓝[≠] (0:ℂ)) (𝓝 (2:ℂ)) := by
    simpa using ((continuous_const.add continuous_id).tendsto (0:ℂ)).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z≠0 at hz
  dsimp [wrongSignResidual]
  field_simp [hz]
  all_goals ring

theorem wrong_sign_residual_not_analytic : ¬AnalyticAt ℂ wrongSignResidual (0:ℂ) := by
  intro h
  have hz : Tendsto (fun z : ℂ=>z) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 := hz.mul (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
  simp only [zero_mul] at h0
  have hf := tendsto_nhds_unique wrong_sign_scaled_limit h0
  norm_num at hf

end RWZ.SpectralContourRemoval
