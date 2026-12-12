import RWZ.LowFrequencyAmplitudeBankZeroResponseConvolutionGlobal

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Resumming a genuinely integrable response column on a logarithmic
seed. The following actual wrapper proves the kernel identity internally;
this private algebra does not assume the desired physical inverse formula. -/
private theorem inverse_from_column {w v g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (L : LowFrequencyAmplitudeOrderedKernel v)
    (hw : Integrable w) (hc : Continuous w)
    (hwH : Integrable (fun u => ‖w u‖*lowFrequencyAmplitudeResolventLogWeight u))
    (hvH : Integrable (fun u => ‖v u‖*lowFrequencyAmplitudeResolventLogWeight u))
    (hg : Continuous g) {D : ℝ} (hD : 0≤D)
    (hb : ∀ u, ‖g u‖≤D*lowFrequencyAmplitudeResolventLogWeight u)
    (hconv : ∀ X z,L.kernel X z=K.kernel X z+∫ u,K.kernel X u*L.kernel u z) (X : ℝ) :
    lowFrequencyAmplitudeResolvent K.kernel g X=g X+∫ z,L.kernel X z*g z := by
  let I := fun Y => ∫ u,K.kernel Y u*g u
  let R := fun Y => ∫ u,L.kernel Y u*g u
  let B := D*(∫ u,‖w u‖*lowFrequencyAmplitudeResolventLogWeight u)
  let C := D*(∫ u,‖v u‖*lowFrequencyAmplitudeResolventLogWeight u)
  have hH (u : ℝ) : 0≤lowFrequencyAmplitudeResolventLogWeight u := by
    linarith [low_frequency_amplitude_resolvent_log_weight_one u]
  have hB : 0≤B := mul_nonneg hD (integral_nonneg (fun u => mul_nonneg (norm_nonneg _) (hH u)))
  have hC : 0≤C := mul_nonneg hD (integral_nonneg (fun u => mul_nonneg (norm_nonneg _) (hH u)))
  have hi := low_frequency_amplitude_resolvent_log_operator K hwH hg hD hb
  have hr := low_frequency_amplitude_resolvent_log_operator L hvH hg hD hb
  have he (Y : ℝ) : R Y=I Y+∫ u,K.kernel Y u*R u := by
    have hf := low_frequency_amplitude_zero_response_weighted_fubini K L hw hvH hg hD hb Y
    have hci : Integrable (fun z => (∫ u,K.kernel Y u*L.kernel u z)*g z) := by
      apply ((hr.1 Y).1.sub (hi.1 Y).1).congr
      exact Eventually.of_forall (fun z => by
        change L.kernel Y z*g z-K.kernel Y z*g z=(∫ u,K.kernel Y u*L.kernel u z)*g z
        rw [hconv Y z]
        ring)
    have hp : R Y=I Y+∫ z,(∫ u,K.kernel Y u*L.kernel u z)*g z := by
      dsimp only [I,R]
      rw [←integral_add (hi.1 Y).1 hci]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by dsimp only;rw [hconv Y z];ring)
    rw [←hf.2] at hp
    exact hp
  have hu := low_frequency_amplitude_resolvent_unique K hw hc hi.2 hB (fun Y => (hi.1 Y).2)
    hr.2 hC (fun Y => (hr.1 Y).2) he
  rw [low_frequency_amplitude_resolvent_seed_shift K hw hc hi.2 hB (fun Y => (hi.1 Y).2) X]
  exact congrArg (fun z : ℂ => g X+z) (congrFun hu X).symm

/-- SAME actual S0 on a log-dominated continuous source, represented by
the actual physical static response column. The column identity, L1 and
all actual majorants are derived; no inverse formula is a caller premise. -/
theorem low_frequency_amplitude_actual_zero_response_series_integral (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1)
    {g : ℝ → ℂ} {B : ℝ} (hB : 0≤B) (hg : Continuous g)
    (hb : ∀ u,‖g u‖≤B*lowFrequencyAmplitudeResolventLogWeight u) (t : ℝ) :
    Integrable (fun u => lowFrequencyAmplitudeZeroResponseInteraction ell A σ (-t) u*g (-u)) ∧
      lowFrequencyAmplitudeActualNIAInverse ell 0 A σ g t=
        g t+∫ u,lowFrequencyAmplitudeZeroResponseInteraction ell A σ (-t) u*g (-u) := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  obtain ⟨D,hD,L,hL⟩ := low_frequency_amplitude_zero_response_ordered_kernel ell hell hA hσ
  have hbr (u : ℝ) : ‖g (-u)‖≤B*lowFrequencyAmplitudeResolventLogWeight u := by
    simpa only [lowFrequencyAmplitudeResolventLogWeight,abs_neg] using hb (-u)
  have hgr := hg.comp continuous_neg
  have hr := low_frequency_amplitude_resolvent_log_operator L
    (low_frequency_amplitude_resolvent_log_moment hD) hgr hB hbr
  have hconv (Y z : ℝ) : L.kernel Y z=K.kernel Y z+∫ u,K.kernel Y u*L.kernel u z := by
    rw [hK,hL]
    exact (low_frequency_amplitude_zero_response_convolution ell hell hA hσ Y z).2
  have hi := inverse_from_column K L (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C) (low_frequency_amplitude_resolvent_log_moment hC)
    (low_frequency_amplitude_resolvent_log_moment hD) hgr hB hbr hconv (-t)
  refine ⟨by simpa only [hL] using (hr.1 (-t)).1,?_⟩
  simpa only [hK,hL,Function.comp_def,neg_neg,lowFrequencyAmplitudeActualNIAInverse] using hi

end RWZ
