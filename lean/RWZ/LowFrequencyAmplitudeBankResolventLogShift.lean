import RWZ.LowFrequencyAmplitudeBankResolventLogOperator

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_const_seed (K : ℝ → ℝ → ℂ) (c : ℂ) (X : ℝ) :
    lowFrequencyAmplitudeResolvent K (fun _ => c) X=c*lowFrequencyAmplitudeOrderedEnvelope K X := by
  have ht (n : ℕ) : lowFrequencyAmplitudeResolventTerm K (fun _ => c) n=
      fun Y => c*lowFrequencyAmplitudeOrderedTerm K n Y := by
    induction n with
    | zero => funext Y; simp only [lowFrequencyAmplitudeResolventTerm,lowFrequencyAmplitudeOrderedTerm,mul_one,Nat.rec_zero]
    | succ n ih =>
      funext Y
      change (∫ u, K Y u*lowFrequencyAmplitudeResolventTerm K (fun _ => c) n u)=
        c*(∫ u, K Y u*lowFrequencyAmplitudeOrderedTerm K n u)
      rw [ih,←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by ring)
  simp only [lowFrequencyAmplitudeResolvent,lowFrequencyAmplitudeOrderedEnvelope,ht,tsum_mul_left]

/-- Exact seeded-series shift. The SAME raw constructor acts on a
logarithmically growing seed; one genuine ordered application is bounded. -/
theorem low_frequency_amplitude_resolvent_seed_shift {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w)
    (hh : Continuous (fun X => ∫ u, K.kernel X u*g u)) {B : ℝ} (hB : 0≤B)
    (hb : ∀ X, ‖∫ u, K.kernel X u*g u‖≤B) (X : ℝ) :
    lowFrequencyAmplitudeResolvent K.kernel g X=g X+
      lowFrequencyAmplitudeResolvent K.kernel (fun Y => ∫ u, K.kernel Y u*g u) X := by
  let h := fun Y : ℝ => ∫ u, K.kernel Y u*g u
  have ht (n : ℕ) : lowFrequencyAmplitudeResolventTerm K.kernel g (n+1)=
      lowFrequencyAmplitudeResolventTerm K.kernel h n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext Y
      change (∫ u, K.kernel Y u*lowFrequencyAmplitudeResolventTerm K.kernel g (n+1) u)=
        ∫ u, K.kernel Y u*lowFrequencyAmplitudeResolventTerm K.kernel h n u
      rw [ih]
  have hs := low_frequency_amplitude_resolvent_summable K hw hc hh hB hb X
  have htSum : Summable (fun n : ℕ => lowFrequencyAmplitudeResolventTerm K.kernel g (n+1) X) := by
    simpa only [ht] using hs
  have hgSum : Summable (fun n : ℕ => lowFrequencyAmplitudeResolventTerm K.kernel g n X) :=
    (summable_nat_add_iff 1).mp htSum
  unfold lowFrequencyAmplitudeResolvent
  rw [hgSum.tsum_eq_zero_add]
  change g X+_=g X+_
  simp only [ht,h]

theorem low_frequency_amplitude_resolvent_log_tendsto {α : Type*} {w : ℝ → ℂ}
    (K : α → LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w)
    (hw : Integrable w) (hc : Continuous w)
    (hwH : Integrable (fun u => ‖w u‖*lowFrequencyAmplitudeResolventLogWeight u))
    {l : Filter α} [l.IsCountablyGenerated] {g : α → ℝ → ℂ} {g0 : ℝ → ℂ} {D : ℝ} (hD : 0≤D)
    (hg : ∀ᶠ a in l, Continuous (g a) ∧ ∀ u, ‖g a u‖≤D*lowFrequencyAmplitudeResolventLogWeight u)
    (hg0 : Continuous g0) (hb0 : ∀ u, ‖g0 u‖≤D*lowFrequencyAmplitudeResolventLogWeight u)
    (hK : ∀ X u, Tendsto (fun a => (K a).kernel X u) l (𝓝 (K0.kernel X u)))
    (hglim : ∀ u, Tendsto (fun a => g a u) l (𝓝 (g0 u))) (X : ℝ) :
    Tendsto (fun a => lowFrequencyAmplitudeResolvent (K a).kernel (g a) X) l
      (𝓝 (lowFrequencyAmplitudeResolvent K0.kernel g0 X)) := by
  let B := D*(∫ u, ‖w u‖*lowFrequencyAmplitudeResolventLogWeight u)
  have hB : 0≤B := mul_nonneg hD (integral_nonneg (fun u => mul_nonneg (norm_nonneg _) (by
    linarith [low_frequency_amplitude_resolvent_log_weight_one u])))
  have hh0 := low_frequency_amplitude_resolvent_log_operator K0 hwH hg0 hD hb0
  have hh : ∀ᶠ a in l, Continuous (fun Y => ∫ u, (K a).kernel Y u*g a u) ∧
      ∀ Y, ‖∫ u, (K a).kernel Y u*g a u‖≤B := by
    filter_upwards [hg] with a ha
    have h := low_frequency_amplitude_resolvent_log_operator (K a) hwH ha.1 hD ha.2
    exact ⟨h.2,fun Y => (h.1 Y).2⟩
  have hi (Y : ℝ) := low_frequency_amplitude_resolvent_log_operator_tendsto K K0 hwH hD hg hK hglim Y
  have hs := low_frequency_amplitude_resolvent_tendsto K K0 hw hc hB hh hK hi X
  have h := (hglim X).add hs
  rw [←low_frequency_amplitude_resolvent_seed_shift K0 hw hc hh0.2 hB (fun Y => (hh0.1 Y).2) X] at h
  apply h.congr'
  filter_upwards [hh] with a ha
  exact (low_frequency_amplitude_resolvent_seed_shift (K a) hw hc ha.1 hB ha.2 X).symm

end RWZ
