import RWZ.LowFrequencyBranchFirstMatchedForcing

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter
open scoped Topology

noncomputable def matchingParameter (ν : ℝ) : ℝ := (ν⁻¹)^((1:ℝ)/3)

theorem matching_parameter_limit : Tendsto matchingParameter (𝓝[>] (0:ℝ)) atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_inv_nhdsGT_zero

theorem actual_frequency_reparametrization {ν : ℝ} (hν : 0<ν) :
    frequency (matchingParameter ν)=ν := by
  have hp : matchingParameter ν^3=ν⁻¹ := by
    unfold matchingParameter
    rw [←Real.rpow_natCast,←Real.rpow_mul (inv_nonneg.mpr hν.le)]
    norm_num
  dsimp [frequency]
  rw [hp,one_div,inv_inv]

/-- The matching parameter covers every sufficiently small positive
frequency. This is a genuine frequency limit, not a subsequence claim. -/
theorem actual_forcing_first_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      ∀ t : ℝ,0≤t →
      Tendsto (fun ν : ℝ => actualForcing ell ν A σ t/(-(ν:ℂ))+
        (Real.log ν:ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I) (𝓝[>] 0)
        (𝓝 (spatialSeed ell C (exteriorRayPoint A 0 σ t))) := by
  obtain ⟨C,hC⟩ := actual_matched_forcing_first_limit ell hell
  refine ⟨C,fun A hA σ hσ t ht => ?_⟩
  have h := (hC A hA σ hσ t ht).comp matching_parameter_limit
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  change 0<ν at hν
  dsimp [Function.comp_def,laplace,logFactor]
  rw [actual_frequency_reparametrization hν]
  ring

/-- Both physical banks have one derived renormalized operator-forcing
limit at each real anchor. This does not yet assert a first jet of UP:
the actual inverse action and its spatial-bank identity remain consumers. -/
theorem actual_both_bank_forcing_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      Tendsto (fun ν : ℝ => actualForcing ell ν A σ 0/(-(ν:ℂ))+
        (Real.log ν:ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I) (𝓝[>] 0)
        (𝓝 (C+SpatialForcing.firstForcingFinitePart ell A)) := by
  obtain ⟨C,hC⟩ := actual_forcing_first_limit ell hell
  refine ⟨C,fun A hA σ hσ => ?_⟩
  simpa only [spatialSeed,SpatialForcing.firstForcingFinitePart,exteriorRayPoint,
    zero_mul,mul_zero,add_zero,Complex.ofReal_zero,add_sub_assoc] using
      hC A hA σ hσ 0 le_rfl

end RWZ.LowFrequencyBranchFirst.Matched
