import RWZ.ExteriorJostOverlap

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric
open scoped Topology

def closedDamping : Set ℂ := {z | 0 ≤ z.re ∧ z ≠ 0}

theorem kernel_parameter_continuous {z : ℂ} (hz : z ≠ 0) (x u : ℝ) :
    ContinuousAt (fun v => complexHorizonKernel v x u) z := by
  unfold complexHorizonKernel
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact mul_ne_zero (by norm_num) hz

theorem term_closed_continuous {W : ℝ → ℂ} (hW : Integrable W) :
    ∀ n x, ContinuousOn (fun z => term W z n x) closedDamping := by
  intro n
  induction n with
  | zero => intro x; exact continuousOn_const
  | succ n ih =>
    intro x z hz
    let d := ‖z‖/2
    have hd : 0 < d := by dsimp [d]; exact half_pos (norm_pos_iff.mpr hz.2)
    have hdz : d < ‖z‖ := by dsimp [d]; linarith [norm_pos_iff.mpr hz.2]
    have hnorm : ∀ᶠ v in 𝓝[closedDamping] z, d ≤ ‖v‖ :=
      (((continuous_norm.tendsto z).eventually (eventually_gt_nhds hdz)).mono (fun _ h => h.le)).filter_mono
        nhdsWithin_le_nhds
    let F : ℂ → ℝ → ℂ := fun v u => complexHorizonKernel v x u*W u*term W v n u
    let A := (mass W/d)^n/d
    have hm : ∀ᶠ v in 𝓝[closedDamping] z, AEStronglyMeasurable (F v) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (((complex_horizon_kernel_continuous_right v x).aestronglyMeasurable.mul
        hW.aestronglyMeasurable).mul (term_control hv.1 hv.2 hW n).1.aestronglyMeasurable)
    have hb : ∀ᶠ v in 𝓝[closedDamping] z, ∀ᵐ u, ‖F v u‖ ≤ A*‖W u‖ := by
      filter_upwards [hnorm,self_mem_nhdsWithin] with v hvn hv
      apply Eventually.of_forall
      intro u
      have hk : ‖complexHorizonKernel v x u‖ ≤ 1/d :=
        (complex_horizon_kernel_bound hv.1 hv.2 x u).trans (one_div_le_one_div_of_le hd hvn)
      dsimp [F]
      rw [norm_mul,norm_mul]
      calc
        _ ≤ ((1/d)*‖W u‖)*(mass W/d)^n := mul_le_mul
          (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
          (term_d_bound hv.1 hv.2 hW hd hvn n u) (norm_nonneg _) (by have := mass_nonneg W; positivity)
        _ = _ := by dsimp [A]; ring
    apply continuousWithinAt_of_dominated hm hb (hW.norm.const_mul A)
    exact Eventually.of_forall (fun u =>
      (((kernel_parameter_continuous hz.2 x u).continuousWithinAt.mul continuousWithinAt_const).mul (ih u z hz)))

theorem envelope_closed_continuous {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) :
    ContinuousOn (fun z => envelope W z) closedDamping := by
  intro z hz
  apply continuousWithinAt_pi.mpr
  intro x
  let d := ‖z‖/2
  have hd : 0 < d := by dsimp [d]; exact half_pos (norm_pos_iff.mpr hz.2)
  have hdz : d < ‖z‖ := by dsimp [d]; linarith [norm_pos_iff.mpr hz.2]
  let U := closedDamping ∩ {v : ℂ | d ≤ ‖v‖}
  have hzU : z ∈ U := ⟨hz,hdz.le⟩
  have hUmem : U ∈ 𝓝[closedDamping] z := by
    apply Filter.inter_mem self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (by
      exact ((continuous_norm.tendsto z).eventually (eventually_gt_nhds hdz)).mono (fun _ h => h.le))
  have hf (n : ℕ) : ContinuousOn (fun v => term W v n x) U :=
    (term_closed_continuous hi n x).mono inter_subset_left
  have hb (n : ℕ) (v : ℂ) (hv : v ∈ U) :
      ‖term W v n x‖ ≤ (mass W/d)^n/(n.factorial:ℝ) := by
    apply (term_uniform_bound hv.1.1 hv.1.2 hi hc n x).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by have := mass_nonneg W; positivity)
      (div_le_div_of_nonneg_left (mass_nonneg W) hd hv.2) n
  have hsum := continuousOn_tsum hf (Real.summable_pow_div_factorial (mass W/d)) hb
  exact (hsum z hzU).mono_of_mem_nhdsWithin hUmem

end RWZ.ExteriorJost
