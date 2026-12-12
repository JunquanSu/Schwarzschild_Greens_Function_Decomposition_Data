import RWZ.SpecialFrequencyStrengthContourFarBounds

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1800000

noncomputable def strengthContourFarJetW (σ t : ℝ) : ℂ :=
  wronskian (strengthContourFar σ t (-4)) (strengthContourFarPrime σ t (-4))
    (deriv (strengthContourFar σ t) (-4)) (deriv (strengthContourFarPrime σ t) (-4))

/-- The Cauchy estimate applies to the actual fixed-geometry parameter
family. No assertion obtained by differentiating an endpoint limit is used. -/
theorem strength_contour_far_jet_bound :
    ∃ K : ℝ, 0<K ∧ ∀ σ t : ℝ, (σ=1 ∨ σ=-1) → 0≤t →
      ‖strengthContourFar σ t (-4)‖ ≤ K*Real.exp (-t/4) ∧
      ‖strengthContourFarPrime σ t (-4)‖ ≤ K*Real.exp (-t/4) ∧
      ‖deriv (strengthContourFar σ t) (-4)‖ ≤ 8*K*Real.exp (-t/4) ∧
      ‖deriv (strengthContourFarPrime σ t) (-4)‖ ≤ 8*K*Real.exp (-t/4) := by
  obtain ⟨K,hK,hb⟩ := strength_contour_far_disk_bound
  refine ⟨K,hK,?_⟩
  intro σ t hσ ht
  have hA := far_parameter_holomorphic .axial 2 (by norm_num) (bank_derivative_admissible hσ) t
  have h0 := (hA.1.differentiableOn).diffContOnCl_ball (bank_derivative_disk_subset hσ)
  have h1 := (hA.2.differentiableOn).diffContOnCl_ball (bank_derivative_disk_subset hσ)
  have hv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/8) h0
    (fun s hs => (hb σ t s hσ ht (sphere_subset_closedBall hs)).1)
  have hp := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/8) h1
    (fun s hs => (hb σ t s hσ ht (sphere_subset_closedBall hs)).2)
  refine ⟨(hb σ t (-4) hσ ht (by simp)).1,(hb σ t (-4) hσ ht (by simp)).2,?_,?_⟩
  · convert hv using 1 <;> ring
  · convert hp using 1 <;> ring

/-- Actual far endpoint term, including frequency-jet normalization and
BOTH spatial rows, vanishes on each of the two decaying rays. -/
theorem strength_contour_far_jet_W_atTop {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    Tendsto (strengthContourFarJetW σ) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := strength_contour_far_jet_bound
  have hexp : Tendsto (fun t:ℝ => Real.exp (-t/2)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    convert hh using 1
    funext t
    simp only [Function.comp_apply,id_eq]
    congr 1
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using hexp.const_mul (16*K^2))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨h0,h1,h2,h3⟩ := hb σ t hσ ht
  have hW : ‖strengthContourFarJetW σ t‖ ≤
      ‖strengthContourFar σ t (-4)‖*‖deriv (strengthContourFarPrime σ t) (-4)‖+
      ‖deriv (strengthContourFar σ t) (-4)‖*‖strengthContourFarPrime σ t (-4)‖ := by
    simpa [strengthContourFarJetW,wronskian,norm_mul] using norm_sub_le
      (strengthContourFar σ t (-4)*deriv (strengthContourFarPrime σ t) (-4))
      (deriv (strengthContourFar σ t) (-4)*strengthContourFarPrime σ t (-4))
  have hp0 := mul_le_mul h0 h3 (norm_nonneg _) (by positivity : 0≤K*Real.exp (-t/4))
  have hp1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity : 0≤8*K*Real.exp (-t/4))
  have he : Real.exp (-t/4)^2=Real.exp (-t/2) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ (K*Real.exp (-t/4))*(8*K*Real.exp (-t/4))+
        (8*K*Real.exp (-t/4))*(K*Real.exp (-t/4)) := hW.trans (add_le_add hp0 hp1)
    _ = 16*K^2*Real.exp (-t/2) := by rw [←he]; ring

end RWZ
