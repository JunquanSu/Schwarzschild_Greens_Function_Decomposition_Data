import RWZ.LowFrequencyAmplitudeComparison
import RWZ.ExteriorJostSeries

/-! Frequency-uniform ordered comparison. The physical constructor is a
separate consumer; this file supplies no desired Jost limit as a premise. -/
namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

structure LowFrequencyAmplitudeOrderedKernel (w : ℝ → ℂ) where
  kernel : ℝ → ℝ → ℂ
  row : ∀ X, Continuous (kernel X)
  column : ∀ u, Continuous (fun X => kernel X u)
  support : ∀ X u, X ≤ u → kernel X u = 0
  bound : ∀ X u, ‖kernel X u‖ ≤ ‖w u‖

noncomputable def lowFrequencyAmplitudeOrderedTerm (K : ℝ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | n+1 => fun X => ∫ u, K X u*lowFrequencyAmplitudeOrderedTerm K n u

theorem low_frequency_amplitude_ordered_operator {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w)
    {f : ℝ → ℂ} (hf : Continuous f) {A : ℝ} (_hA : 0 ≤ A) (hb : ∀ u, ‖f u‖ ≤ A) :
    (∀ X, Integrable (fun u => K.kernel X u*f u) ∧
      ‖∫ u, K.kernel X u*f u‖ ≤ A*ExteriorJost.mass w) ∧
    Continuous (fun X => ∫ u, K.kernel X u*f u) := by
  have hm (X : ℝ) : AEStronglyMeasurable (fun u => K.kernel X u*f u) :=
    ((K.row X).mul hf).aestronglyMeasurable
  have hd (X u : ℝ) : ‖K.kernel X u*f u‖ ≤ A*‖w u‖ := by
    rw [norm_mul]
    exact (mul_le_mul (K.bound X u) (hb u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hmajor := hw.norm.const_mul A
  have hi (X : ℝ) : Integrable (fun u => K.kernel X u*f u) :=
    hmajor.mono' (hm X) (Eventually.of_forall (hd X))
  constructor
  · intro X
    refine ⟨hi X,?_⟩
    calc
      _ ≤ ∫ u, ‖K.kernel X u*f u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, A*‖w u‖ := integral_mono (hi X).norm hmajor (hd X)
      _ = _ := integral_const_mul _ _
  · apply continuous_of_dominated hm (fun X => Eventually.of_forall (hd X)) hmajor
    exact Eventually.of_forall (fun u => (K.column u).mul continuous_const)

theorem low_frequency_amplitude_ordered_term_control {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) :
    ∀ n, Continuous (lowFrequencyAmplitudeOrderedTerm K.kernel n) ∧
      ∀ X, ‖lowFrequencyAmplitudeOrderedTerm K.kernel n X‖ ≤ (ExteriorJost.mass w)^n := by
  intro n
  induction n with
  | zero => constructor; exact continuous_const; intro X; simp [lowFrequencyAmplitudeOrderedTerm]
  | succ n ih =>
    have h := low_frequency_amplitude_ordered_operator K hw ih.1
      (show 0 ≤ (ExteriorJost.mass w)^n by exact pow_nonneg (ExteriorJost.mass_nonneg w) n) ih.2
    refine ⟨h.2,fun X => ?_⟩
    exact (h.1 X).2.trans_eq (by rw [pow_succ])

theorem low_frequency_amplitude_ordered_factorial {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) :
    ∀ n X, ‖lowFrequencyAmplitudeOrderedTerm K.kernel n X‖ ≤
      (ExteriorJost.pastMass w X)^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero => intro X; simp [lowFrequencyAmplitudeOrderedTerm]
  | succ n ih =>
    intro X
    have hcontrol := low_frequency_amplitude_ordered_term_control K hw n
    have hi := (low_frequency_amplitude_ordered_operator K hw hcontrol.1
      (show 0 ≤ (ExteriorJost.mass w)^n by exact pow_nonneg (ExteriorJost.mass_nonneg w) n) hcontrol.2).1 X
    have hrestrict : (∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖) =
        ∫ u, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
        rw [K.support X u (le_of_lt (lt_of_not_ge hu))]; simp)
    calc
      _ ≤ ∫ u, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖ := norm_integral_le_integral_norm _
      _ = ∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖ := hrestrict.symm
      _ ≤ ∫ u in Iic X, ‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ) := by
        apply integral_mono_ae hi.1.norm.integrableOn
          ((ExteriorJost.moment_integrable hw hc n).div_const _).integrableOn
        exact Eventually.of_forall (fun u => by
          dsimp only
          rw [norm_mul]
          exact (mul_le_mul (K.bound X u) (ih u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
      _ = (ExteriorJost.pastMass w X)^(n+1)/((n+1).factorial:ℝ) := by
        rw [integral_div,ExteriorJost.moment hw hc,Nat.factorial_succ]
        push_cast
        field_simp

noncomputable def lowFrequencyAmplitudeOrderedEnvelope (K : ℝ → ℝ → ℂ) (X : ℝ) : ℂ :=
  ∑' n, lowFrequencyAmplitudeOrderedTerm K n X

theorem low_frequency_amplitude_ordered_summable {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (X : ℝ) :
    Summable (fun n => lowFrequencyAmplitudeOrderedTerm K.kernel n X) :=
  Summable.of_norm_bounded _ (Real.summable_pow_div_factorial (ExteriorJost.pastMass w X))
    (fun n => low_frequency_amplitude_ordered_factorial K hw hc n X)

theorem low_frequency_amplitude_ordered_envelope_bound {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (X : ℝ) :
    ‖lowFrequencyAmplitudeOrderedEnvelope K.kernel X‖ ≤ Real.exp (ExteriorJost.mass w) := by
  apply ((norm_tsum_le_tsum_norm (low_frequency_amplitude_ordered_summable K hw hc X).norm).trans
    (tsum_le_tsum (fun n => low_frequency_amplitude_ordered_factorial K hw hc n X)
      (low_frequency_amplitude_ordered_summable K hw hc X).norm
      (Real.summable_pow_div_factorial (ExteriorJost.pastMass w X)))).trans
  rw [(ExteriorJost.exp_hasSum (ExteriorJost.pastMass w X)).tsum_eq]
  exact Real.exp_le_exp.mpr (ExteriorJost.partial_le hw X)

theorem low_frequency_amplitude_ordered_term_uniform {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (n : ℕ) (X : ℝ) :
    ‖lowFrequencyAmplitudeOrderedTerm K.kernel n X‖ ≤ (ExteriorJost.mass w)^n/(n.factorial:ℝ) :=
  (low_frequency_amplitude_ordered_factorial K hw hc n X).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (ExteriorJost.partial_nonneg w X)
      (ExteriorJost.partial_le hw X) n) (by positivity))

theorem low_frequency_amplitude_ordered_envelope_continuous {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) :
    Continuous (lowFrequencyAmplitudeOrderedEnvelope K.kernel) :=
  continuous_tsum (fun n => (low_frequency_amplitude_ordered_term_control K hw n).1)
    (Real.summable_pow_div_factorial (ExteriorJost.mass w))
    (fun n X => low_frequency_amplitude_ordered_term_uniform K hw hc n X)

theorem low_frequency_amplitude_ordered_integral_norm {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (n : ℕ) (X : ℝ) :
    (∫ u, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖) ≤
      (ExteriorJost.mass w)^(n+1)/((n+1).factorial:ℝ) := by
  have hcontrol := low_frequency_amplitude_ordered_term_control K hw n
  have hi := (low_frequency_amplitude_ordered_operator K hw hcontrol.1
    (show 0 ≤ (ExteriorJost.mass w)^n by exact pow_nonneg (ExteriorJost.mass_nonneg w) n) hcontrol.2).1 X
  have he : (∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖) =
      ∫ u, ‖K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [K.support X u (le_of_lt (lt_of_not_ge hu))]; simp)
  rw [←he]
  calc
    _ ≤ ∫ u in Iic X, ‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ) := by
      apply integral_mono_ae hi.1.norm.integrableOn
        ((ExteriorJost.moment_integrable hw hc n).div_const _).integrableOn
      exact Eventually.of_forall (fun u => by
        dsimp only
        rw [norm_mul]
        exact (mul_le_mul (K.bound X u) (low_frequency_amplitude_ordered_factorial K hw hc n u)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    _ = (ExteriorJost.pastMass w X)^(n+1)/((n+1).factorial:ℝ) := by
      rw [integral_div,ExteriorJost.moment hw hc,Nat.factorial_succ]
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (ExteriorJost.partial_nonneg w X)
      (ExteriorJost.partial_le hw X) (n+1)) (by positivity)

theorem low_frequency_amplitude_ordered_equation {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (X : ℝ) :
    lowFrequencyAmplitudeOrderedEnvelope K.kernel X =
      1+∫ u, K.kernel X u*lowFrequencyAmplitudeOrderedEnvelope K.kernel u := by
  let F := fun (n : ℕ) (u : ℝ) => K.kernel X u*lowFrequencyAmplitudeOrderedTerm K.kernel n u
  have hi (n : ℕ) : Integrable (F n) :=
    (low_frequency_amplitude_ordered_operator K hw (low_frequency_amplitude_ordered_term_control K hw n).1
      (show 0 ≤ (ExteriorJost.mass w)^n by exact pow_nonneg (ExteriorJost.mass_nonneg w) n)
      (low_frequency_amplitude_ordered_term_control K hw n).2).1 X |>.1
  have hs : Summable (fun n => ∫ u, ‖F n u‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _))
      (fun n => low_frequency_amplitude_ordered_integral_norm K hw hc n X)
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (ExteriorJost.mass w)))
  have hswap := integral_tsum_of_summable_integral_norm hi hs
  have hseries := low_frequency_amplitude_ordered_summable K hw hc X
  unfold lowFrequencyAmplitudeOrderedEnvelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑' n, ∫ u, F n u) = _
  rw [hswap]
  simp only [F,tsum_mul_left]

theorem low_frequency_amplitude_ordered_term_tendsto {α : Type*} {w : ℝ → ℂ}
    (K : α → LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w)
    (hw : Integrable w) (hc : Continuous w) {l : Filter α} [l.IsCountablyGenerated]
    (hK : ∀ X u, Tendsto (fun a => (K a).kernel X u) l (𝓝 (K0.kernel X u))) :
    ∀ n X, Tendsto (fun a => lowFrequencyAmplitudeOrderedTerm (K a).kernel n X) l
      (𝓝 (lowFrequencyAmplitudeOrderedTerm K0.kernel n X)) := by
  intro n
  induction n with
  | zero => intro X; exact tendsto_const_nhds
  | succ n ih =>
    intro X
    apply tendsto_integral_filter_of_dominated_convergence (fun u => (ExteriorJost.mass w)^n*‖w u‖)
    · exact Eventually.of_forall (fun a => ((K a).row X).aestronglyMeasurable.mul
        (low_frequency_amplitude_ordered_term_control (K a) hw n).1.aestronglyMeasurable)
    · exact Eventually.of_forall (fun a => Eventually.of_forall (fun u => by
        rw [norm_mul]
        exact (mul_le_mul ((K a).bound X u) ((low_frequency_amplitude_ordered_term_control (K a) hw n).2 u)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)))
    · exact hw.norm.const_mul ((ExteriorJost.mass w)^n)
    · exact Eventually.of_forall (fun u => (hK X u).mul (ih u))

theorem low_frequency_amplitude_ordered_envelope_tendsto {α : Type*} {w : ℝ → ℂ}
    (K : α → LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w)
    (hw : Integrable w) (hc : Continuous w) {l : Filter α} [l.IsCountablyGenerated]
    (hK : ∀ X u, Tendsto (fun a => (K a).kernel X u) l (𝓝 (K0.kernel X u))) (X : ℝ) :
    Tendsto (fun a => lowFrequencyAmplitudeOrderedEnvelope (K a).kernel X) l
      (𝓝 (lowFrequencyAmplitudeOrderedEnvelope K0.kernel X)) := by
  apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (ExteriorJost.mass w))
  · intro n
    exact low_frequency_amplitude_ordered_term_tendsto K K0 hw hc hK n X
  · exact Eventually.of_forall (fun a n => low_frequency_amplitude_ordered_term_uniform (K a) hw hc n X)

theorem low_frequency_amplitude_ordered_error {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (X : ℝ) :
    ‖lowFrequencyAmplitudeOrderedEnvelope K.kernel X-1‖ ≤
      Real.exp (ExteriorJost.mass w)*ExteriorJost.pastMass w X := by
  have hi := (low_frequency_amplitude_ordered_operator K hw
    (low_frequency_amplitude_ordered_envelope_continuous K hw hc) (Real.exp_pos _).le
    (fun u => low_frequency_amplitude_ordered_envelope_bound K hw hc u)).1 X
  rw [low_frequency_amplitude_ordered_equation K hw hc X,add_sub_cancel_left]
  have he : (∫ u in Iic X, K.kernel X u*lowFrequencyAmplitudeOrderedEnvelope K.kernel u) =
      ∫ u, K.kernel X u*lowFrequencyAmplitudeOrderedEnvelope K.kernel u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [K.support X u (le_of_lt (lt_of_not_ge hu))]; ring)
  rw [←he]
  calc
    _ ≤ ∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeOrderedEnvelope K.kernel u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic X, Real.exp (ExteriorJost.mass w)*‖w u‖ := by
      apply integral_mono_ae hi.1.norm.integrableOn (hw.norm.const_mul _).integrableOn
      exact Eventually.of_forall (fun u => by
        dsimp only
        rw [norm_mul]
        exact (mul_le_mul (K.bound X u) (low_frequency_amplitude_ordered_envelope_bound K hw hc u)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simp [ExteriorJost.pastMass,GreenKernel.Volt.partialMass,abs_of_nonneg (norm_nonneg _)]

theorem low_frequency_amplitude_ordered_unit {w : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) :
    Tendsto (lowFrequencyAmplitudeOrderedEnvelope K.kernel) atBot (𝓝 1) := by
  have hz := (ExteriorJost.partial_atBot hw).const_mul (Real.exp (ExteriorJost.mass w))
  simp only [mul_zero] at hz
  have hn : Tendsto (fun X => ‖lowFrequencyAmplitudeOrderedEnvelope K.kernel X-1‖) atBot (𝓝 0) :=
    squeeze_zero (fun X => norm_nonneg _) (fun X => low_frequency_amplitude_ordered_error K hw hc X) hz
  have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hn).add_const (1:ℂ)
  simpa only [sub_add_cancel,zero_add] using h

end RWZ


