import RWZ.SpecialFrequencyStrengthContourDownIntegral

namespace RWZ
open Set Filter Metric MeasureTheory
open scoped Topology
set_option maxHeartbeats 1800000

/-- Actual finite-leg frequency variation, obtained from ordinary
two-frequency FTC and dominated convergence with the actual AS disk
bound. It preserves the physical row U_X and the descent orientation. -/
theorem strength_contour_actual_down_jet_integral {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    strengthContourDownJetW σ bankDerivativeHeight = strengthContourFarJetW σ 0+
      8*ExteriorJost.speed σ*(∫t in Icc (0:ℝ) bankDerivativeHeight,(strengthContourDown σ t (-4)).1^2) := by
  let H := fun s:ℂ => strengthContourDownPairW σ s bankDerivativeHeight-strengthContourDownPairW σ s 0
  have hH := (strength_contour_down_frequency_derivative hσ bankDerivativeHeight).sub
    (strength_contour_down_frequency_derivative hσ 0)
  have ht := hasDerivAt_iff_tendsto_slope.mp hH
  have hcenter (t:ℝ) : strengthContourDownPairW σ (-4) t=0 := by simp [strengthContourDownPairW,wronskian]
  simp only [slope_fun_def_field,hcenter,sub_self,sub_zero,sub_neg_eq_add] at ht
  have hId : Tendsto (fun s:ℂ => s) (𝓝[≠] (-4:ℂ)) (𝓝 (-4:ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := (strength_contour_down_integral_continuous hσ).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (-4:ℂ)≤𝓝 (-4:ℂ))
  have hr := ((hId.sub_const 4).const_mul (-ExteriorJost.speed σ)).mul hi
  have hr' : Tendsto (fun s:ℂ => -ExteriorJost.speed σ*(s-4)*strengthContourDownIntegral σ s)
      (𝓝[≠] (-4:ℂ)) (𝓝 (8*ExteriorJost.speed σ*strengthContourDownIntegral σ (-4))) := by
    convert hr using 1 <;> ring
  have he : (fun s:ℂ => H s/(s+4)) =ᶠ[𝓝[≠] (-4:ℂ)]
      (fun s:ℂ => -ExteriorJost.speed σ*(s-4)*strengthContourDownIntegral σ s) := by
    have hD : closedBall (-4:ℂ) (1/8:ℝ)∈𝓝[≠] (-4:ℂ) := nhdsWithin_le_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall)
    filter_upwards [hD,self_mem_nhdsWithin] with s hs hne
    simp only [mem_compl_iff,mem_singleton_iff] at hne
    have hn : s+4≠0 := by intro hh; apply hne; linear_combination hh
    have hh := strength_contour_actual_down_variation hσ (strength_contour_disk_frequency hs).2.2
    apply (div_eq_iff hn).mpr
    dsimp [H]
    linear_combination -hh
  have hh := tendsto_nhds_unique ht (hr'.congr' he.symm)
  rw [strength_contour_down_far_jet hσ] at hh
  simp only [strengthContourDownIntegral,pow_two] at hh ⊢
  linear_combination hh

end RWZ
