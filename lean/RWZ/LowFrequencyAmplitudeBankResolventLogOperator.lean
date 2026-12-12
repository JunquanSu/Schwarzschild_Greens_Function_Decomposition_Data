import RWZ.LowFrequencyAmplitudeBankResolventLogWeight
import RWZ.LowFrequencyAmplitudeBankResolventParameter

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_log_operator {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w)
    (hwH : Integrable (fun u => ‖w u‖*lowFrequencyAmplitudeResolventLogWeight u))
    (hg : Continuous g) {D : ℝ} (_hD : 0≤D)
    (hb : ∀ u, ‖g u‖≤D*lowFrequencyAmplitudeResolventLogWeight u) :
    (∀ X, Integrable (fun u => K.kernel X u*g u) ∧ ‖∫ u, K.kernel X u*g u‖≤
      D*(∫ u, ‖w u‖*lowFrequencyAmplitudeResolventLogWeight u)) ∧
    Continuous (fun X => ∫ u, K.kernel X u*g u) := by
  have hm (X : ℝ) : AEStronglyMeasurable (fun u => K.kernel X u*g u) :=
    ((K.row X).mul hg).aestronglyMeasurable
  have hd (X u : ℝ) : ‖K.kernel X u*g u‖≤D*(‖w u‖*lowFrequencyAmplitudeResolventLogWeight u) := by
    rw [norm_mul]
    exact (mul_le_mul (K.bound X u) (hb u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hmajor := hwH.const_mul D
  have hi (X : ℝ) : Integrable (fun u => K.kernel X u*g u) :=
    hmajor.mono' (hm X) (Eventually.of_forall (hd X))
  constructor
  · intro X
    refine ⟨hi X,?_⟩
    calc
      _ ≤ ∫ u, ‖K.kernel X u*g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, D*(‖w u‖*lowFrequencyAmplitudeResolventLogWeight u) := integral_mono (hi X).norm hmajor (hd X)
      _ = _ := integral_const_mul _ _
  · apply continuous_of_dominated hm (fun X => Eventually.of_forall (hd X)) hmajor
    exact Eventually.of_forall (fun u => (K.column u).mul continuous_const)

theorem low_frequency_amplitude_resolvent_log_operator_tendsto {α : Type*} {w : ℝ → ℂ}
    (K : α → LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w)
    (hwH : Integrable (fun u => ‖w u‖*lowFrequencyAmplitudeResolventLogWeight u))
    {l : Filter α} [l.IsCountablyGenerated] {g : α → ℝ → ℂ} {g0 : ℝ → ℂ} {D : ℝ} (_hD : 0≤D)
    (hg : ∀ᶠ a in l, Continuous (g a) ∧ ∀ u, ‖g a u‖≤D*lowFrequencyAmplitudeResolventLogWeight u)
    (hK : ∀ X u, Tendsto (fun a => (K a).kernel X u) l (𝓝 (K0.kernel X u)))
    (hglim : ∀ u, Tendsto (fun a => g a u) l (𝓝 (g0 u))) (X : ℝ) :
    Tendsto (fun a => ∫ u, (K a).kernel X u*g a u) l (𝓝 (∫ u, K0.kernel X u*g0 u)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => D*(‖w u‖*lowFrequencyAmplitudeResolventLogWeight u))
  · filter_upwards [hg] with a ha
    exact ((K a).row X).aestronglyMeasurable.mul ha.1.aestronglyMeasurable
  · filter_upwards [hg] with a ha
    exact Eventually.of_forall (fun u => by
      rw [norm_mul]
      exact (mul_le_mul ((K a).bound X u) (ha.2 u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  · exact hwH.const_mul D
  · exact Eventually.of_forall (fun u => (hK X u).mul (hglim u))

end RWZ
