import RWZ.LowFrequencyAmplitudeOrdered

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Explicit inhomogeneous ordered series, with the supplied seed as
zeroth term. No choice of a desired solution is made. -/
noncomputable def lowFrequencyAmplitudeResolventTerm (K : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  Nat.rec g (fun _ f X => ∫ u, K X u*f u) n

theorem low_frequency_amplitude_resolvent_term_control {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) :
    ∀ n, Continuous (lowFrequencyAmplitudeResolventTerm K.kernel g n) ∧
      ∀ X, ‖lowFrequencyAmplitudeResolventTerm K.kernel g n X‖≤D*(ExteriorJost.mass w)^n := by
  intro n
  induction n with
  | zero => exact ⟨hg,fun X => by simpa only [lowFrequencyAmplitudeResolventTerm,pow_zero,mul_one] using hb X⟩
  | succ n ih =>
    have hn : 0≤D*(ExteriorJost.mass w)^n := mul_nonneg hD (pow_nonneg (ExteriorJost.mass_nonneg w) n)
    have h := low_frequency_amplitude_ordered_operator K hw ih.1 hn ih.2
    refine ⟨h.2,fun X => ?_⟩
    exact (h.1 X).2.trans_eq (by rw [pow_succ]; ring)

theorem low_frequency_amplitude_resolvent_factorial {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) : ∀ n X,
      ‖lowFrequencyAmplitudeResolventTerm K.kernel g n X‖≤D*(ExteriorJost.pastMass w X)^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero => intro X; simpa only [lowFrequencyAmplitudeResolventTerm,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] using hb X
  | succ n ih =>
    intro X
    have ht := low_frequency_amplitude_resolvent_term_control K hw hg hD hb n
    have hi := (low_frequency_amplitude_ordered_operator K hw ht.1
      (mul_nonneg hD (pow_nonneg (ExteriorJost.mass_nonneg w) n)) ht.2).1 X |>.1
    have hr : (∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖)=
        ∫ u, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
        rw [K.support X u (le_of_lt (lt_of_not_ge hu))]; simp)
    have hm : Integrable (fun u => D*‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ)) := by
      simpa only [mul_assoc] using ((ExteriorJost.moment_integrable hw hc n).const_mul D).div_const (n.factorial:ℝ)
    calc
      _ ≤ ∫ u, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖ := norm_integral_le_integral_norm _
      _ = ∫ u in Iic X, ‖K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u‖ := hr.symm
      _ ≤ ∫ u in Iic X, D*‖w u‖*(ExteriorJost.pastMass w u)^n/(n.factorial:ℝ) := by
        apply integral_mono_ae hi.norm.integrableOn hm.integrableOn
        exact Eventually.of_forall (fun u => by
          dsimp only
          rw [norm_mul]
          exact (mul_le_mul (K.bound X u) (ih u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
      _ = D*(ExteriorJost.pastMass w X)^(n+1)/((n+1).factorial:ℝ) := by
        simp_rw [mul_assoc D]
        rw [integral_div,integral_const_mul,ExteriorJost.moment hw hc,Nat.factorial_succ]
        push_cast
        field_simp

theorem low_frequency_amplitude_resolvent_term_uniform {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) (n : ℕ) (X : ℝ) :
    ‖lowFrequencyAmplitudeResolventTerm K.kernel g n X‖≤D*((ExteriorJost.mass w)^n/(n.factorial:ℝ)) := by
  apply (low_frequency_amplitude_resolvent_factorial K hw hc hg hD hb n X).trans
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (ExteriorJost.partial_nonneg w X) (ExteriorJost.partial_le hw X) n) hD) (by positivity)

noncomputable def lowFrequencyAmplitudeResolvent (K : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∑' n, lowFrequencyAmplitudeResolventTerm K g n X

theorem low_frequency_amplitude_resolvent_summable {w g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (hw : Integrable w) (hc : Continuous w) (hg : Continuous g)
    {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖g X‖≤D) (X : ℝ) :
    Summable (fun n => lowFrequencyAmplitudeResolventTerm K.kernel g n X) :=
  Summable.of_norm_bounded _ ((Real.summable_pow_div_factorial (ExteriorJost.mass w)).mul_left D)
    (fun n => low_frequency_amplitude_resolvent_term_uniform K hw hc hg hD hb n X)

end RWZ
