import RWZ.LowFrequencyAmplitudeBankResolventSeries
import RWZ.LowFrequencyAmplitudeIdentification

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_unique {w g f : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w)
    (hg : Continuous g) {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D)
    (hf : Continuous f) {B : ℝ} (hB : 0≤B) (hfb : ∀ X, ‖f X‖≤B)
    (he : ∀ X, f X=g X+∫ u, K.kernel X u*f u) : f=lowFrequencyAmplitudeResolvent K.kernel g := by
  have hs := low_frequency_amplitude_resolvent_continuous K hw hc hg hD hb
  have hbound := low_frequency_amplitude_resolvent_bound K hw hc hg hD hb
  have hDb : 0≤D*Real.exp (ExteriorJost.mass w) := mul_nonneg hD (Real.exp_pos _).le
  have hfi := low_frequency_amplitude_ordered_operator K hw hf hB hfb
  have hsi := low_frequency_amplitude_ordered_operator K hw hs hDb hbound
  have hdif (X : ℝ) : f X-lowFrequencyAmplitudeResolvent K.kernel g X=
      ∫ u, K.kernel X u*(f u-lowFrequencyAmplitudeResolvent K.kernel g u) := by
    rw [he X,low_frequency_amplitude_resolvent_equation K hw hc hg hD hb X]
    simp_rw [mul_sub]
    rw [integral_sub (hfi.1 X).1 (hsi.1 X).1]
    ring
  have hz := low_frequency_amplitude_ordered_homogeneous_unique K hw hc (hf.sub hs)
    (show 0≤B+D*Real.exp (ExteriorJost.mass w) from add_nonneg hB hDb)
    (fun X => (norm_sub_le _ _).trans (add_le_add (hfb X) (hbound X))) hdif
  funext X
  exact sub_eq_zero.mp (congrFun hz X)

theorem low_frequency_amplitude_resolvent_one (K : ℝ → ℝ → ℂ) :
    lowFrequencyAmplitudeResolvent K (fun _ => 1)=lowFrequencyAmplitudeOrderedEnvelope K := by
  have ht (n : ℕ) : lowFrequencyAmplitudeResolventTerm K (fun _ => 1) n=lowFrequencyAmplitudeOrderedTerm K n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext X
      change (∫ u, K X u*lowFrequencyAmplitudeResolventTerm K (fun _ => 1) n u)=
        ∫ u, K X u*lowFrequencyAmplitudeOrderedTerm K n u
      rw [ih]
  funext X
  simp only [lowFrequencyAmplitudeResolvent,lowFrequencyAmplitudeOrderedEnvelope,ht]

theorem low_frequency_amplitude_resolvent_neg (K : ℝ → ℝ → ℂ) (g : ℝ → ℂ) :
    lowFrequencyAmplitudeResolvent K (fun X => -g X)=fun X => -lowFrequencyAmplitudeResolvent K g X := by
  have ht (n : ℕ) : lowFrequencyAmplitudeResolventTerm K (fun X => -g X) n=
      fun X => -lowFrequencyAmplitudeResolventTerm K g n X := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext X
      change (∫ u, K X u*lowFrequencyAmplitudeResolventTerm K (fun X => -g X) n u)=
        -(∫ u, K X u*lowFrequencyAmplitudeResolventTerm K g n u)
      rw [ih]
      simp only [mul_neg,integral_neg]
  funext X
  simp only [lowFrequencyAmplitudeResolvent,ht,tsum_neg]

end RWZ
