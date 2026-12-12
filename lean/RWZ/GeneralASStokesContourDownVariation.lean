import RWZ.GeneralASStokesContourDownIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RWZ
open Set Filter Metric MeasureTheory
open scoped Topology
set_option maxHeartbeats 1800000

/-- Actual finite-leg frequency variation, obtained from ordinary
two-frequency FTC and dominated convergence with the actual AS disk
bound. It preserves the physical row U_X and the descent orientation. -/
theorem gasc_actual_down_jet_integral (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    gascDownJetW ell σ bankDerivativeHeight = gascFarJetW ell σ 0+
      (-2*waeAS ell)*ExteriorJost.speed σ*(∫t in Icc (0:ℝ) bankDerivativeHeight,(gascDown ell σ t (waeAS ell)).1^2) := by
  let H := fun s:ℂ => gascDownPairW ell σ s bankDerivativeHeight-gascDownPairW ell σ s 0
  have hH := (gasc_down_frequency_derivative ell hell hσ bankDerivativeHeight).sub
    (gasc_down_frequency_derivative ell hell hσ 0)
  have ht := hasDerivAt_iff_tendsto_slope.mp hH
  have hcenter (t:ℝ) : gascDownPairW ell σ (waeAS ell) t=0 := by simp [gascDownPairW,wronskian]
  simp only [slope_fun_def_field,hcenter,sub_self,sub_zero,sub_neg_eq_add] at ht
  have hId : Tendsto (fun s:ℂ => s) (𝓝[≠] (waeAS ell)) (𝓝 (waeAS ell)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := (gasc_down_integral_continuous ell hell hσ).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (waeAS ell)≤𝓝 (waeAS ell))
  have hr := ((hId.add_const (waeAS ell)).const_mul (-ExteriorJost.speed σ)).mul hi
  have hr' : Tendsto (fun s:ℂ => -ExteriorJost.speed σ*(s+waeAS ell)*gascDownIntegral ell σ s)
      (𝓝[≠] (waeAS ell)) (𝓝 ((-2*waeAS ell)*ExteriorJost.speed σ*gascDownIntegral ell σ (waeAS ell))) := by
    convert hr using 1 <;> ring
  have he : (fun s:ℂ => H s/(s-waeAS ell)) =ᶠ[𝓝[≠] (waeAS ell)]
      (fun s:ℂ => -ExteriorJost.speed σ*(s+waeAS ell)*gascDownIntegral ell σ s) := by
    have hD : closedBall (waeAS ell) (1/8:ℝ)∈𝓝[≠] (waeAS ell) := nhdsWithin_le_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall)
    filter_upwards [hD,self_mem_nhdsWithin] with s hs hne
    simp only [mem_compl_iff,mem_singleton_iff] at hne
    have hn : s-waeAS ell≠0 := by intro hh; apply hne; linear_combination hh
    have hh := gasc_actual_down_variation ell hell hσ (gasc_disk_frequency ell hell hs).2.2
    apply (div_eq_iff hn).mpr
    dsimp [H]
    linear_combination -hh
  have hh := tendsto_nhds_unique ht (hr'.congr' he.symm)
  rw [gasc_down_far_jet ell hell hσ] at hh
  simp only [gascDownIntegral,pow_two] at hh ⊢
  linear_combination hh

end RWZ
