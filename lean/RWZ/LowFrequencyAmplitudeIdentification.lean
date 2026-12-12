import RWZ.LowFrequencyAmplitudeActualEquation
import RWZ.LowFrequencyAmplitudeSolution

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_ordered_homogeneous_unique {w f : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w)
    (hf : Continuous f) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ X, ‖f X‖ ≤ A)
    (he : ∀ X, f X = ∫ u, K.kernel X u*f u) : f = 0 := by
  have hi (X : ℝ) := (low_frequency_amplitude_ordered_operator K hw hf hA hb).1 X |>.1
  have hfactor : ∀ n X, ‖f X‖ ≤ A*(ExteriorJost.pastMass w X)^n/(n.factorial:ℝ) := by
    intro n
    induction n with
    | zero => intro X; simpa using hb X
    | succ n ih =>
      intro X
      have hrestrict : (∫ u in Iic X, ‖K.kernel X u*f u‖) = ∫ u, ‖K.kernel X u*f u‖ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
          rw [K.support X u (le_of_lt (lt_of_not_ge hu))]; simp)
      calc
        _ = ‖∫ u, K.kernel X u*f u‖ := congrArg norm (he X)
        _ ≤ ∫ u, ‖K.kernel X u*f u‖ := norm_integral_le_integral_norm _
        _ = ∫ u in Iic X, ‖K.kernel X u*f u‖ := hrestrict.symm
        _ ≤ ∫ u in Iic X, A*‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ) := by
          have hmajor : IntegrableOn (fun u => A*‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ)) (Iic X) := by
            simpa only [mul_assoc] using (((ExteriorJost.moment_integrable hw hc n).const_mul A).div_const (n.factorial:ℝ)).integrableOn
          apply integral_mono_ae (hi X).norm.integrableOn hmajor
          exact Eventually.of_forall (fun u => by
            dsimp only
            rw [norm_mul]
            exact (mul_le_mul (K.bound X u) (ih u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
        _ = A*(ExteriorJost.pastMass w X)^(n+1)/((n+1).factorial:ℝ) := by
          simp_rw [mul_assoc A]
          rw [integral_div,integral_const_mul,ExteriorJost.moment hw hc,Nat.factorial_succ]
          push_cast
          field_simp
  funext X
  have ht := ((Real.summable_pow_div_factorial (ExteriorJost.pastMass w X)).tendsto_atTop_zero).const_mul A
  simp only [mul_zero] at ht
  have hz : ‖f X‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall (fun n => by
    simpa only [mul_div_assoc] using hfactor n X))
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

theorem low_frequency_amplitude_interaction_integral (ell : ℕ) (s : ℂ) (f : ℝ → ℂ) (X : ℝ) :
    (∫ u, lowFrequencyAmplitudeInteraction ell s X u*f (max (-u) 0)) =
      -(∫ Y in Ioi (max (-X) 0), lowFrequencyAmplitudeKernel ell s (max (-X) 0) Y*
        lowFrequencyAmplitudePerturbation ell s Y*f Y) := by
  have hn := integral_neg_eq_self (fun Y : ℝ => -lowFrequencyAmplitudeKernel ell s (max (-X) 0) Y*
    lowFrequencyAmplitudePerturbation ell s Y*f (max Y 0)) volume
  simp only [neg_neg] at hn
  change (∫ u, -lowFrequencyAmplitudeKernel ell s (max (-X) 0) (-u)*
    lowFrequencyAmplitudePerturbation ell s (-u)*f (max (-u) 0)) = _
  rw [hn]
  have hr : (∫ Y in Ioi (max (-X) 0), -lowFrequencyAmplitudeKernel ell s (max (-X) 0) Y*
      lowFrequencyAmplitudePerturbation ell s Y*f (max Y 0)) =
      ∫ Y, -lowFrequencyAmplitudeKernel ell s (max (-X) 0) Y*lowFrequencyAmplitudePerturbation ell s Y*f (max Y 0) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun Y hY => by
      rw [low_frequency_amplitude_kernel_zero ell s (le_of_not_gt hY)]; simp)
  rw [←hr]
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hY0 : 0 ≤ Y := (le_max_right (-X) 0).trans hY.le
  rw [max_eq_left hY0]
  ring

/-- Actual Jost/comparison identification, with all L1/endpoint and boundedness
premises supplied by physical proofs. No low-frequency limit is a premise. -/
theorem low_frequency_amplitude_actual_ratio_eq_comparison (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {X : ℝ} (hX : 0 ≤ X) :
    lowFrequencyAmplitudeActualRatio ell σ s X = lowFrequencyAmplitudeComparisonRatio ell s hs X := by
  let K := lowFrequencyAmplitudeOrderedPhysical ell hs
  let f := fun t : ℝ => lowFrequencyAmplitudeActualRatio ell σ s (max (-t) 0)
  let g := lowFrequencyAmplitudeOrderedEnvelope K.kernel
  have hw := low_frequency_amplitude_weight_integrable ell
  have hc := low_frequency_amplitude_weight_continuous ell
  have hfc : Continuous f := (continuous_iff_continuousAt.mpr
    (fun Y => (low_frequency_amplitude_actual_ratio_derivative ell hell σ hs Y).continuousAt)).comp
      (continuous_neg.max continuous_const)
  have hgc : Continuous g := low_frequency_amplitude_ordered_envelope_continuous K hw hc
  obtain ⟨A,hA,hAb⟩ := low_frequency_amplitude_actual_ratio_bounded ell hell hσ hs hs0 hd
  let C := Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeWeight ell))
  have hC : 0 < C := Real.exp_pos _
  have hfb (t : ℝ) : ‖f t‖ ≤ A := hAb _ (le_max_right _ _)
  have hgb (t : ℝ) : ‖g t‖ ≤ C := low_frequency_amplitude_ordered_envelope_bound K hw hc t
  have hfe (t : ℝ) : f t = 1+∫ u, K.kernel t u*f u := by
    change lowFrequencyAmplitudeActualRatio ell σ s (max (-t) 0) = 1+∫ u,
      lowFrequencyAmplitudeInteraction ell s t u*lowFrequencyAmplitudeActualRatio ell σ s (max (-u) 0)
    rw [low_frequency_amplitude_interaction_integral]
    exact low_frequency_amplitude_actual_volterra_equation ell hell hσ hs hs0 hd (le_max_right _ _)
  have hge (t : ℝ) : g t = 1+∫ u, K.kernel t u*g u :=
    low_frequency_amplitude_ordered_equation K hw hc t
  have hdif : ∀ t, f t-g t = ∫ u, K.kernel t u*(f u-g u) := by
    intro t
    have hfi := (low_frequency_amplitude_ordered_operator K hw hfc hA.le hfb).1 t |>.1
    have hgi := (low_frequency_amplitude_ordered_operator K hw hgc hC.le hgb).1 t |>.1
    rw [hfe t,hge t]
    simp_rw [mul_sub]
    rw [integral_sub hfi hgi]
    ring
  have hz := low_frequency_amplitude_ordered_homogeneous_unique K hw hc (hfc.sub hgc)
    (show 0 ≤ A+C by positivity) (fun t => (norm_sub_le _ _).trans (add_le_add (hfb t) (hgb t))) hdif
  have he := congrFun hz (-X)
  have heq : f (-X) = g (-X) := sub_eq_zero.mp he
  simpa only [f,g,lowFrequencyAmplitudeComparisonRatio,neg_neg,max_eq_left hX] using heq

end RWZ
