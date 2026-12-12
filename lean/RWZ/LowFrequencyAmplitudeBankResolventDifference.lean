import RWZ.LowFrequencyAmplitudeBankResolventUnique

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Sign convention I=-A: this is (A-A0)E0, not its negative. -/
noncomputable def lowFrequencyAmplitudeResolventForcing (K K0 : ℝ → ℝ → ℂ) (X : ℝ) : ℂ :=
  (∫ u, K0 X u*lowFrequencyAmplitudeOrderedEnvelope K0 u)-
    ∫ u, K X u*lowFrequencyAmplitudeOrderedEnvelope K0 u

theorem low_frequency_amplitude_resolvent_forcing_control {w w0 : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w0)
    (hw : Integrable w) (_hc : Continuous w) (hw0 : Integrable w0) (hc0 : Continuous w0) :
    Continuous (lowFrequencyAmplitudeResolventForcing K.kernel K0.kernel) ∧
      ∀ X, ‖lowFrequencyAmplitudeResolventForcing K.kernel K0.kernel X‖≤
        Real.exp (ExteriorJost.mass w0)*(ExteriorJost.mass w0+ExteriorJost.mass w) := by
  have hE := low_frequency_amplitude_ordered_envelope_continuous K0 hw0 hc0
  have hb := low_frequency_amplitude_ordered_envelope_bound K0 hw0 hc0
  have hi0 := low_frequency_amplitude_ordered_operator K0 hw0 hE (Real.exp_pos _).le hb
  have hi := low_frequency_amplitude_ordered_operator K hw hE (Real.exp_pos _).le hb
  refine ⟨hi0.2.sub hi.2,fun X => ?_⟩
  exact ((norm_sub_le _ _).trans (add_le_add (hi0.1 X).2 (hi.1 X).2)).trans_eq (by ring)

/-- Exact inverse-action identity for two constructed TRUE ordered
operators. No parameter derivative, small operator norm or target forcing
asymptotic is supplied. The actual NIA consumer fixes both kernels. -/
theorem low_frequency_amplitude_resolvent_unit_difference {w w0 : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w0)
    (hw : Integrable w) (hc : Continuous w) (hw0 : Integrable w0) (hc0 : Continuous w0) :
    (fun X => lowFrequencyAmplitudeOrderedEnvelope K.kernel X-lowFrequencyAmplitudeOrderedEnvelope K0.kernel X)=
      fun X => -lowFrequencyAmplitudeResolvent K.kernel (lowFrequencyAmplitudeResolventForcing K.kernel K0.kernel) X := by
  let E := lowFrequencyAmplitudeOrderedEnvelope K.kernel
  let E0 := lowFrequencyAmplitudeOrderedEnvelope K0.kernel
  let F := lowFrequencyAmplitudeResolventForcing K.kernel K0.kernel
  let D := Real.exp (ExteriorJost.mass w0)*(ExteriorJost.mass w0+ExteriorJost.mass w)
  let B := Real.exp (ExteriorJost.mass w)+Real.exp (ExteriorJost.mass w0)
  have hD : 0≤D := mul_nonneg (Real.exp_pos _).le (add_nonneg (ExteriorJost.mass_nonneg _) (ExteriorJost.mass_nonneg _))
  have hB : 0≤B := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hE := low_frequency_amplitude_ordered_envelope_continuous K hw hc
  have hE0 := low_frequency_amplitude_ordered_envelope_continuous K0 hw0 hc0
  have hb := low_frequency_amplitude_ordered_envelope_bound K hw hc
  have hb0 := low_frequency_amplitude_ordered_envelope_bound K0 hw0 hc0
  have hF := low_frequency_amplitude_resolvent_forcing_control K K0 hw hc hw0 hc0
  have hFn : Continuous (fun X => -F X) := hF.1.neg
  have hFnb (X : ℝ) : ‖-F X‖≤D := by rw [norm_neg]; exact hF.2 X
  have hfb (X : ℝ) : ‖E X-E0 X‖≤B := (norm_sub_le _ _).trans (add_le_add (hb X) (hb0 X))
  have hi := low_frequency_amplitude_ordered_operator K hw hE (Real.exp_pos _).le hb
  have hi0 := low_frequency_amplitude_ordered_operator K hw hE0 (Real.exp_pos _).le hb0
  have he (X : ℝ) : E X-E0 X= -F X+∫ u, K.kernel X u*(E u-E0 u) := by
    change lowFrequencyAmplitudeOrderedEnvelope K.kernel X-lowFrequencyAmplitudeOrderedEnvelope K0.kernel X=_
    rw [low_frequency_amplitude_ordered_equation K hw hc X,
      low_frequency_amplitude_ordered_equation K0 hw0 hc0 X]
    dsimp only [F,lowFrequencyAmplitudeResolventForcing]
    simp_rw [mul_sub]
    rw [integral_sub (hi.1 X).1 (hi0.1 X).1]
    ring
  have hu := low_frequency_amplitude_resolvent_unique K hw hc hFn hD hFnb (hE.sub hE0) hB hfb he
  rw [low_frequency_amplitude_resolvent_neg] at hu
  exact hu

end RWZ
