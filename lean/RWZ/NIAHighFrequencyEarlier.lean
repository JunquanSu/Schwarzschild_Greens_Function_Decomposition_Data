import RWZ.NIAHighFrequencyEarlierWindow

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- ACTUAL RW strict earlier-time failure of the ORDINARY improper cut
integral. A nonzero normalized moving INTEGRAL contradicts its Cauchy
criterion. No pointwise divergence, absolute-envelope test or desired
matching/rate/denominator hypothesis is substituted for that argument. -/
theorem actual_rw_earlier_not_improper (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : T<spatialBudget X Y) :
    ∃ a0 : ℝ, 0<a0 ∧ ∀ a : ℝ, a0≤a →
      ¬ ∃ l : ℂ, Tendsto (fun B => ∫ ν in a..B,actualTimeDensity .axial ell hell ν X Y T)
        atTop (𝓝 l) := by
  obtain ⟨νc,hνc,hc⟩ := actual_rw_density_continuous ell hell X Y T
  let a0 := max (νc+1) 1
  refine ⟨a0,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro a ha hl
  obtain ⟨l,hl⟩ := hl
  have hca : νc<a := by
    have hh := (le_max_left (νc+1) 1).trans ha
    linarith
  have hd : 0<spatialBudget X Y-T := sub_pos.mpr hT
  have hzero := earlier_windows_zero_of_improper hca hd hc hl
  have hnon := actual_rw_earlier_window_limit ell hell hX hY hd
  rw [show spatialBudget X Y-(spatialBudget X Y-T)=T by ring] at hnon
  have he := tendsto_nhds_unique hnon hzero
  exact (Complex.ofReal_ne_zero.mpr (earlier_moment_nonzero .axial (dominantChannel X Y)
    (spatialBudget X Y-T))) he

end RWZ.NIAHighFrequency
