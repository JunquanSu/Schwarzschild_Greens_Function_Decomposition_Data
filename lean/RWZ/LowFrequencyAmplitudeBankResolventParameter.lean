import RWZ.LowFrequencyAmplitudeBankResolvent

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_term_tendsto {α : Type*} {w : ℝ → ℂ}
    (K : α → LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w)
    (hw : Integrable w) (_hc : Continuous w) {l : Filter α} [l.IsCountablyGenerated]
    {g : α → ℝ → ℂ} {g0 : ℝ → ℂ} {D : ℝ} (hD : 0≤D)
    (hg : ∀ᶠ a in l, Continuous (g a) ∧ ∀ u, ‖g a u‖≤D)
    (hK : ∀ X u, Tendsto (fun a => (K a).kernel X u) l (𝓝 (K0.kernel X u)))
    (hglim : ∀ u, Tendsto (fun a => g a u) l (𝓝 (g0 u))) :
    ∀ n X, Tendsto (fun a => lowFrequencyAmplitudeResolventTerm (K a).kernel (g a) n X) l
      (𝓝 (lowFrequencyAmplitudeResolventTerm K0.kernel g0 n X)) := by
  intro n
  induction n with
  | zero => intro X; exact hglim X
  | succ n ih =>
    intro X
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => D*(ExteriorJost.mass w)^n*‖w u‖)
    · filter_upwards [hg] with a ha
      exact ((K a).row X).aestronglyMeasurable.mul
        (low_frequency_amplitude_resolvent_term_control (K a) hw ha.1 hD ha.2 n).1.aestronglyMeasurable
    · filter_upwards [hg] with a ha
      exact Eventually.of_forall (fun u => by
        rw [norm_mul]
        exact (mul_le_mul ((K a).bound X u)
          ((low_frequency_amplitude_resolvent_term_control (K a) hw ha.1 hD ha.2 n).2 u)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    · exact hw.norm.const_mul _
    · exact Eventually.of_forall (fun u => (hK X u).mul (ih u))

theorem low_frequency_amplitude_resolvent_tendsto {α : Type*} {w : ℝ → ℂ}
    (K : α → LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w)
    (hw : Integrable w) (hc : Continuous w) {l : Filter α} [l.IsCountablyGenerated]
    {g : α → ℝ → ℂ} {g0 : ℝ → ℂ} {D : ℝ} (hD : 0≤D)
    (hg : ∀ᶠ a in l, Continuous (g a) ∧ ∀ u, ‖g a u‖≤D)
    (hK : ∀ X u, Tendsto (fun a => (K a).kernel X u) l (𝓝 (K0.kernel X u)))
    (hglim : ∀ u, Tendsto (fun a => g a u) l (𝓝 (g0 u))) (X : ℝ) :
    Tendsto (fun a => lowFrequencyAmplitudeResolvent (K a).kernel (g a) X) l
      (𝓝 (lowFrequencyAmplitudeResolvent K0.kernel g0 X)) := by
  apply tendsto_tsum_of_dominated_convergence ((Real.summable_pow_div_factorial (ExteriorJost.mass w)).mul_left D)
  · intro n
    exact low_frequency_amplitude_resolvent_term_tendsto K K0 hw hc hD hg hK hglim n X
  · filter_upwards [hg] with a ha n
    exact low_frequency_amplitude_resolvent_term_uniform (K a) hw hc ha.1 hD ha.2 n X

end RWZ
