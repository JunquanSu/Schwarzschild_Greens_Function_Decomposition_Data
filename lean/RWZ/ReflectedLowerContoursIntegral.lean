import RWZ.ReflectedLowerContoursIdentity

namespace RWZ.ReflectedLowerContours
open Set Filter Metric Real Complex MeasureTheory intervalIntegral
open scoped Topology

/-- Transfer actual absolute arc decay through a PROVED pointwise split.
The physical consumers below discharge all three inputs from actual
kernel/source/arc theorems, not from desired reflection bounds. -/
theorem absolute_arc_of_full_sub_direct {F D G : ℕ→ℝ→ℂ}
    (hF : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (F n) volume 0 Real.pi)
    (hD : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (D n) volume 0 Real.pi)
    (he : ∀ᶠ n : ℕ in atTop, ∀θ∈Icc (0:ℝ) Real.pi, G n θ=F n θ-D n θ)
    (hFa : Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖F n θ‖) atTop (𝓝 0))
    (hDa : Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖D n θ‖) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (G n) volume 0 Real.pi) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖G n θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, G n θ) atTop (𝓝 0) := by
  have hi : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (G n) volume 0 Real.pi := by
    filter_upwards [hF,hD,he] with n hnF hnD hne
    apply (hnF.sub hnD).congr
    rw [Set.uIoc_of_le Real.pi_pos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact (hne θ ⟨hθ.1.le,hθ.2⟩).symm
  have hb : ∀ᶠ n : ℕ in atTop,
      (∫ θ in (0:ℝ)..Real.pi, ‖G n θ‖)≤
        (∫ θ in (0:ℝ)..Real.pi, ‖F n θ‖)+(∫ θ in (0:ℝ)..Real.pi, ‖D n θ‖) := by
    filter_upwards [hF,hD,he,hi] with n hnF hnD hne hnG
    calc
      _ ≤ ∫ θ in (0:ℝ)..Real.pi, (‖F n θ‖+‖D n θ‖) := by
        apply intervalIntegral.integral_mono_on Real.pi_pos.le hnG.norm (hnF.norm.add hnD.norm)
        intro θ hθ
        rw [hne θ hθ]
        exact norm_sub_le _ _
      _ = _ := intervalIntegral.integral_add hnF.norm hnD.norm
  have hGa : Tendsto (fun n : ℕ=>∫ θ in (0:ℝ)..Real.pi, ‖G n θ‖) atTop (𝓝 0) := by
    apply _root_.squeeze_zero' (Eventually.of_forall fun n=>
      intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le (fun θ=>norm_nonneg _)) hb
    simpa only [add_zero] using hFa.add hDa
  refine ⟨hi,hGa,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact _root_.squeeze_zero (fun n=>norm_nonneg _)
    (fun n=>intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le) hGa

end RWZ.ReflectedLowerContours
