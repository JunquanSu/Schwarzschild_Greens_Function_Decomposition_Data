import RWZ.SpecialFrequencyStrengthContourFarVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def strengthContourFarIntegral (σ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), strengthContourFar σ t (-4)*strengthContourFar σ t s

theorem strength_contour_far_integral_continuous {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    ContinuousAt (strengthContourFarIntegral σ) (-4) := by
  obtain ⟨K,hK,hb⟩ := strength_contour_far_disk_bound
  have hD : closedBall (-4:ℂ) (1/8:ℝ) ∈ 𝓝 (-4:ℂ) :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall
  let bound := fun t:ℝ => K^2*Real.exp (-t/2)
  have hi : IntegrableOn bound (Ioi 0) := by
    have he : bound=(fun t:ℝ => K^2*Real.exp ((-1/2)*t)) := by
      funext t; dsimp [bound]; congr 2; ring
    rw [he]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul _
  have hm : ∀ᶠ s:ℂ in 𝓝 (-4:ℂ), AEStronglyMeasurable
      (fun t => strengthContourFar σ t (-4)*strengthContourFar σ t s) (volume.restrict (Ioi 0)) := by
    filter_upwards [hD] with s hs
    exact ((strength_contour_far_value_continuous hσ (by simp)).mul
      (strength_contour_far_value_continuous hσ hs)).aestronglyMeasurable.restrict
  have hbound : ∀ᶠ s:ℂ in 𝓝 (-4:ℂ), ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖strengthContourFar σ t (-4)*strengthContourFar σ t s‖ ≤ bound t := by
    filter_upwards [hD] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    have hh := mul_le_mul (hb σ t (-4) hσ ht.le (by simp)).1 (hb σ t s hσ ht.le hs).1
      (norm_nonneg _) (by positivity : 0≤K*Real.exp (-t/4))
    have he : Real.exp (-t/4)^2=Real.exp (-t/2) := by rw [←Real.exp_nat_mul]; congr 1; ring
    apply hh.trans_eq
    dsimp [bound]
    rw [←he]
    ring
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun s:ℂ => strengthContourFar σ t (-4)*strengthContourFar σ t s) (𝓝 (-4:ℂ))
        (𝓝 (strengthContourFar σ t (-4)*strengthContourFar σ t (-4))) := by
    filter_upwards [] with t
    have ha := (far_parameter_holomorphic .axial 2 (by norm_num) (bank_derivative_admissible hσ) t).1
    have ht := (ha (-4) (bank_derivative_disk_subset hσ (by simp))).continuousAt
    exact tendsto_const_nhds.mul ht
  exact tendsto_integral_filter_of_dominated_convergence bound hm hbound hi hlim

/-- ACTUAL normalized frequency variation on each far bank. It follows
from ordinary two-frequency FTC and dominated convergence, with both
endpoint terms already proved to vanish. No derivative/integral interchange
or Stokes jump is assumed. -/
theorem strength_contour_actual_far_jet_integral {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    strengthContourFarJetW σ 0 =
      8*speed bankDerivativeTilt σ*(∫ t in Ioi (0:ℝ), (strengthContourFar σ t (-4))^2) := by
  have hA := far_parameter_holomorphic .axial 2 (by norm_num) (bank_derivative_admissible hσ) 0
  have h0 := (hA.1 (-4) (bank_derivative_disk_subset hσ (by simp))).differentiableAt.hasDerivAt
  have h1 := (hA.2 (-4) (bank_derivative_disk_subset hσ (by simp))).differentiableAt.hasDerivAt
  have hW : HasDerivAt (fun s => strengthContourFarPairW σ s 0)
      (strengthContourFarJetW σ 0) (-4) := by
    convert ((hasDerivAt_const (-4:ℂ) (strengthContourFar σ 0 (-4))).mul h1).sub
      (h0.mul (hasDerivAt_const (-4:ℂ) (strengthContourFarPrime σ 0 (-4)))) using 1
    dsimp [strengthContourFarJetW,wronskian,strengthContourFar,strengthContourFarPrime]
    rw [show strengthContourFar σ 0 = (fun s => farJost .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s 0) from rfl,
      show strengthContourFarPrime σ 0 = (fun s => farPrime .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s 0) from rfl]
    ring
  have ht := hasDerivAt_iff_tendsto_slope.mp hW
  have hc : strengthContourFarPairW σ (-4) 0=0 := by simp [strengthContourFarPairW,wronskian]
  simp only [slope_fun_def_field,hc,sub_zero,sub_neg_eq_add] at ht
  have hId : Tendsto (fun s:ℂ => s) (𝓝[≠] (-4:ℂ)) (𝓝 (-4:ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := ((hId.sub_const (4:ℂ)).const_mul (-speed bankDerivativeTilt σ)).mul
    ((strength_contour_far_integral_continuous hσ).tendsto.mono_left nhdsWithin_le_nhds)
  have hr' : Tendsto (fun s:ℂ => -speed bankDerivativeTilt σ*(s-4)*strengthContourFarIntegral σ s)
      (𝓝[≠] (-4:ℂ)) (𝓝 (8*speed bankDerivativeTilt σ*strengthContourFarIntegral σ (-4))) := by
    convert hr using 1 <;> ring
  have he : (fun s:ℂ => strengthContourFarPairW σ s 0/(s+4)) =ᶠ[𝓝[≠] (-4:ℂ)]
      (fun s => -speed bankDerivativeTilt σ*(s-4)*strengthContourFarIntegral σ s) := by
    have hD : closedBall (-4:ℂ) (1/8:ℝ) ∈ 𝓝[≠] (-4:ℂ) := nhdsWithin_le_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall)
    filter_upwards [hD,self_mem_nhdsWithin] with s hs hne
    simp only [mem_compl_iff,mem_singleton_iff] at hne
    have hn : s+4≠0 := by
      intro hh
      apply hne
      linear_combination hh
    have hh := strength_contour_actual_far_variation hσ hs
    change speed bankDerivativeTilt σ*(s^2-16)*strengthContourFarIntegral σ s = _ at hh
    apply (div_eq_iff hn).mpr
    linear_combination hh
  have hh := tendsto_nhds_unique ht (hr'.congr' he.symm)
  simpa only [strengthContourFarIntegral,pow_two] using hh

end RWZ
