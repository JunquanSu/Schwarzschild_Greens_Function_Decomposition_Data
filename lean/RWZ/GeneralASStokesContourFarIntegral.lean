import RWZ.GeneralASStokesContourFarVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def gascFarIntegral (ell:ℕ) (σ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), gascFar ell σ t (waeAS ell)*gascFar ell σ t s

theorem gasc_far_integral_continuous (ell:ℕ) (hell:2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    ContinuousAt (gascFarIntegral ell σ) (waeAS ell) := by
  obtain ⟨K,hK,hb⟩ := gasc_far_disk_bound ell hell
  have hD : closedBall (waeAS ell) (1/8:ℝ) ∈ 𝓝 (waeAS ell) :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall
  let bound := fun t:ℝ => K^2*Real.exp (-t/2)
  have hi : IntegrableOn bound (Ioi 0) := by
    have he : bound=(fun t:ℝ => K^2*Real.exp ((-1/2)*t)) := by
      funext t; dsimp [bound]; congr 2; ring
    rw [he]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul _
  have hm : ∀ᶠ s:ℂ in 𝓝 (waeAS ell), AEStronglyMeasurable
      (fun t => gascFar ell σ t (waeAS ell)*gascFar ell σ t s) (volume.restrict (Ioi 0)) := by
    filter_upwards [hD] with s hs
    exact ((gasc_far_value_continuous ell hell hσ (by simp)).mul
      (gasc_far_value_continuous ell hell hσ hs)).aestronglyMeasurable.restrict
  have hbound : ∀ᶠ s:ℂ in 𝓝 (waeAS ell), ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖gascFar ell σ t (waeAS ell)*gascFar ell σ t s‖ ≤ bound t := by
    filter_upwards [hD] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    have hh := mul_le_mul (hb σ t (waeAS ell) hσ ht.le (by simp)).1 (hb σ t s hσ ht.le hs).1
      (norm_nonneg _) (by positivity : 0≤K*Real.exp (-t/4))
    have he : Real.exp (-t/4)^2=Real.exp (-t/2) := by rw [←Real.exp_nat_mul]; congr 1; ring
    apply hh.trans_eq
    dsimp [bound]
    rw [←he]
    ring
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun s:ℂ => gascFar ell σ t (waeAS ell)*gascFar ell σ t s) (𝓝 (waeAS ell))
        (𝓝 (gascFar ell σ t (waeAS ell)*gascFar ell σ t (waeAS ell))) := by
    filter_upwards [] with t
    have ha := (far_parameter_holomorphic .axial ell hell (bank_derivative_admissible hσ) t).1
    have ht := (ha (waeAS ell) (gasc_disk_subset ell hell hσ (by simp))).continuousAt
    exact tendsto_const_nhds.mul ht
  exact tendsto_integral_filter_of_dominated_convergence bound hm hbound hi hlim

/-- ACTUAL normalized frequency variation on each far bank. It follows
from ordinary two-frequency FTC and dominated convergence, with both
endpoint terms already proved to vanish. No derivative/integral interchange
or Stokes jump is assumed. -/
theorem gasc_actual_far_jet_integral (ell:ℕ) (hell:2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    gascFarJetW ell σ 0 =
      (-2*waeAS ell)*speed bankDerivativeTilt σ*(∫ t in Ioi (0:ℝ), (gascFar ell σ t (waeAS ell))^2) := by
  have hA := far_parameter_holomorphic .axial ell hell (bank_derivative_admissible hσ) 0
  have h0 := (hA.1 (waeAS ell) (gasc_disk_subset ell hell hσ (by simp))).differentiableAt.hasDerivAt
  have h1 := (hA.2 (waeAS ell) (gasc_disk_subset ell hell hσ (by simp))).differentiableAt.hasDerivAt
  have hW : HasDerivAt (fun s => gascFarPairW ell σ s 0)
      (gascFarJetW ell σ 0) (waeAS ell) := by
    convert ((hasDerivAt_const (waeAS ell) (gascFar ell σ 0 (waeAS ell))).mul h1).sub
      (h0.mul (hasDerivAt_const (waeAS ell) (gascFarPrime ell σ 0 (waeAS ell)))) using 1
    dsimp [gascFarJetW,wronskian,gascFar,gascFarPrime]
    rw [show gascFar ell σ 0 = (fun s => farJost .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s 0) from rfl,
      show gascFarPrime ell σ 0 = (fun s => farPrime .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ s 0) from rfl]
    ring
  have ht := hasDerivAt_iff_tendsto_slope.mp hW
  have hc : gascFarPairW ell σ (waeAS ell) 0=0 := by simp [gascFarPairW,wronskian]
  simp only [slope_fun_def_field,hc,sub_zero,sub_neg_eq_add] at ht
  have hId : Tendsto (fun s:ℂ => s) (𝓝[≠] (waeAS ell)) (𝓝 (waeAS ell)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := ((hId.add_const (waeAS ell)).const_mul (-speed bankDerivativeTilt σ)).mul
    ((gasc_far_integral_continuous ell hell hσ).tendsto.mono_left nhdsWithin_le_nhds)
  have hr' : Tendsto (fun s:ℂ => -speed bankDerivativeTilt σ*(s+waeAS ell)*gascFarIntegral ell σ s)
      (𝓝[≠] (waeAS ell)) (𝓝 ((-2*waeAS ell)*speed bankDerivativeTilt σ*gascFarIntegral ell σ (waeAS ell))) := by
    convert hr using 1 <;> ring
  have he : (fun s:ℂ => gascFarPairW ell σ s 0/(s-waeAS ell)) =ᶠ[𝓝[≠] (waeAS ell)]
      (fun s => -speed bankDerivativeTilt σ*(s+waeAS ell)*gascFarIntegral ell σ s) := by
    have hD : closedBall (waeAS ell) (1/8:ℝ) ∈ 𝓝[≠] (waeAS ell) := nhdsWithin_le_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall)
    filter_upwards [hD,self_mem_nhdsWithin] with s hs hne
    simp only [mem_compl_iff,mem_singleton_iff] at hne
    have hn : s-waeAS ell≠0 := by
      intro hh
      apply hne
      linear_combination hh
    have hh := gasc_actual_far_variation ell hell hσ hs
    change speed bankDerivativeTilt σ*(s^2-(waeAS ell)^2)*gascFarIntegral ell σ s = _ at hh
    apply (div_eq_iff hn).mpr
    linear_combination hh
  have hh := tendsto_nhds_unique ht (hr'.congr' he.symm)
  simpa only [gascFarIntegral,pow_two] using hh

end RWZ
