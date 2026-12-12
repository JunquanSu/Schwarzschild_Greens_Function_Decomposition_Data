import RWZ.LowFrequencyAmplitudeBankResolventLogShift

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_mul_seed (K : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (c : ℂ) (X : ℝ) :
    lowFrequencyAmplitudeResolvent K (fun Y => c*g Y) X=c*lowFrequencyAmplitudeResolvent K g X := by
  have ht (n : ℕ) : lowFrequencyAmplitudeResolventTerm K (fun Y => c*g Y) n=
      fun Y => c*lowFrequencyAmplitudeResolventTerm K g n Y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext Y
      change (∫ u, K Y u*lowFrequencyAmplitudeResolventTerm K (fun Y => c*g Y) n u)=
        c*(∫ u, K Y u*lowFrequencyAmplitudeResolventTerm K g n u)
      rw [ih,←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by ring)
  simp only [lowFrequencyAmplitudeResolvent,ht,tsum_mul_left]

theorem low_frequency_amplitude_resolvent_add_seed {w g h : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w)
    (hg : Continuous g) (hh : Continuous h) {D E : ℝ} (hD : 0≤D) (hE : 0≤E)
    (hgb : ∀ X, ‖g X‖≤D) (hhb : ∀ X, ‖h X‖≤E) :
    lowFrequencyAmplitudeResolvent K.kernel (fun X => g X+h X)=
      fun X => lowFrequencyAmplitudeResolvent K.kernel g X+lowFrequencyAmplitudeResolvent K.kernel h X := by
  have hScg := low_frequency_amplitude_resolvent_continuous K hw hc hg hD hgb
  have hSch := low_frequency_amplitude_resolvent_continuous K hw hc hh hE hhb
  have hSbg := low_frequency_amplitude_resolvent_bound K hw hc hg hD hgb
  have hSbh := low_frequency_amplitude_resolvent_bound K hw hc hh hE hhb
  have hD' : 0≤D*Real.exp (ExteriorJost.mass w) := mul_nonneg hD (Real.exp_pos _).le
  have hE' : 0≤E*Real.exp (ExteriorJost.mass w) := mul_nonneg hE (Real.exp_pos _).le
  have hi := low_frequency_amplitude_ordered_operator K hw hScg hD' hSbg
  have hj := low_frequency_amplitude_ordered_operator K hw hSch hE' hSbh
  have heq (X : ℝ) : lowFrequencyAmplitudeResolvent K.kernel g X+lowFrequencyAmplitudeResolvent K.kernel h X=
      (g X+h X)+∫ u, K.kernel X u*(lowFrequencyAmplitudeResolvent K.kernel g u+
        lowFrequencyAmplitudeResolvent K.kernel h u) := by
    rw [low_frequency_amplitude_resolvent_equation K hw hc hg hD hgb X,
      low_frequency_amplitude_resolvent_equation K hw hc hh hE hhb X]
    simp_rw [mul_add]
    rw [integral_add (hi.1 X).1 (hj.1 X).1]
    ring
  have hu := low_frequency_amplitude_resolvent_unique K hw hc (hg.add hh) (add_nonneg hD hE)
    (fun X => (norm_add_le _ _).trans (add_le_add (hgb X) (hhb X))) (hScg.add hSch)
    (add_nonneg hD' hE') (fun X => (norm_add_le _ _).trans (add_le_add (hSbg X) (hSbh X))) heq
  exact hu.symm

end RWZ
