import RWZ.LowFrequencyAmplitudeBankResolventTerm

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_bound {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) (X : ℝ) :
    ‖lowFrequencyAmplitudeResolvent K.kernel g X‖≤D*Real.exp (ExteriorJost.mass w) := by
  have hs := low_frequency_amplitude_resolvent_summable K hw hc hg hD hb X
  have hm : Summable (fun n : ℕ => D*((ExteriorJost.mass w)^n/(n.factorial:ℝ))) :=
    (Real.summable_pow_div_factorial (ExteriorJost.mass w)).mul_left D
  have h1 : ‖∑' n : ℕ, lowFrequencyAmplitudeResolventTerm K.kernel g n X‖≤
      ∑' n : ℕ, ‖lowFrequencyAmplitudeResolventTerm K.kernel g n X‖ := norm_tsum_le_tsum_norm hs.norm
  have h2 : (∑' n : ℕ, ‖lowFrequencyAmplitudeResolventTerm K.kernel g n X‖)≤
      ∑' n : ℕ, D*((ExteriorJost.mass w)^n/(n.factorial:ℝ)) :=
    hs.norm.tsum_le_tsum (fun n => low_frequency_amplitude_resolvent_term_uniform K hw hc hg hD hb n X) hm
  have h3 : (∑' n : ℕ, D*((ExteriorJost.mass w)^n/(n.factorial:ℝ)))=D*Real.exp (ExteriorJost.mass w) := by
    rw [tsum_mul_left,(ExteriorJost.exp_hasSum (ExteriorJost.mass w)).tsum_eq]
  exact h1.trans (h2.trans_eq h3)

theorem low_frequency_amplitude_resolvent_continuous {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) : Continuous (lowFrequencyAmplitudeResolvent K.kernel g) :=
  continuous_tsum (fun n => (low_frequency_amplitude_resolvent_term_control K hw hg hD hb n).1)
    ((Real.summable_pow_div_factorial (ExteriorJost.mass w)).mul_left D)
    (fun n X => low_frequency_amplitude_resolvent_term_uniform K hw hc hg hD hb n X)

theorem low_frequency_amplitude_resolvent_integral_norm {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) (n : ℕ) (X : ℝ) :
    (∫ u, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖)≤
      D*((ExteriorJost.mass w)^(n+1)/((n+1).factorial:ℝ)) := by
  have ht := low_frequency_amplitude_resolvent_term_control K hw hg hD hb n
  have hi := (low_frequency_amplitude_ordered_operator K hw ht.1
    (mul_nonneg hD (pow_nonneg (ExteriorJost.mass_nonneg w) n)) ht.2).1 X |>.1
  have he : (∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖)=
      ∫ u, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [K.support X u (le_of_lt (lt_of_not_ge hu))]; simp)
  have hm : Integrable (fun u => D*‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ)) := by
    simpa only [mul_assoc] using ((ExteriorJost.moment_integrable hw hc n).const_mul D).div_const (n.factorial:ℝ)
  rw [←he]
  calc
    _ ≤ ∫ u in Iic X, D*‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ) := by
      apply integral_mono_ae hi.norm.integrableOn hm.integrableOn
      exact Eventually.of_forall (fun u => by
        dsimp only
        rw [norm_mul]
        exact (mul_le_mul (K.bound X u) (low_frequency_amplitude_resolvent_factorial K hw hc hg hD hb n u)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    _ = D*(ExteriorJost.pastMass w X)^(n+1)/((n+1).factorial:ℝ) := by
      simp_rw [mul_assoc D]
      rw [integral_div,integral_const_mul,ExteriorJost.moment hw hc,Nat.factorial_succ]
      push_cast
      field_simp
    _ ≤ _ := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (ExteriorJost.partial_nonneg w X) (ExteriorJost.partial_le hw X) (n+1)) hD) (by positivity)

theorem low_frequency_amplitude_resolvent_equation {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) (X : ℝ) :
    lowFrequencyAmplitudeResolvent K.kernel g X=g X+
      ∫ u, K.kernel X u*lowFrequencyAmplitudeResolvent K.kernel g u := by
  let F := fun (n : ℕ) (u : ℝ) => K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u
  have hi (n : ℕ) : Integrable (F n) :=
    (low_frequency_amplitude_ordered_operator K hw (low_frequency_amplitude_resolvent_term_control K hw hg hD hb n).1
      (mul_nonneg hD (pow_nonneg (ExteriorJost.mass_nonneg w) n))
      (low_frequency_amplitude_resolvent_term_control K hw hg hD hb n).2).1 X |>.1
  have hs : Summable (fun n => ∫ u, ‖F n u‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _))
      (fun n => low_frequency_amplitude_resolvent_integral_norm K hw hc hg hD hb n X)
      (((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (ExteriorJost.mass w))).mul_left D)
  have hswap := integral_tsum_of_summable_integral_norm hi hs
  have hseries := low_frequency_amplitude_resolvent_summable K hw hc hg hD hb X
  unfold lowFrequencyAmplitudeResolvent
  rw [hseries.tsum_eq_zero_add]
  change g X+(∑' n, ∫ u, F n u)=_
  rw [hswap]
  simp only [F,tsum_mul_left]

end RWZ
