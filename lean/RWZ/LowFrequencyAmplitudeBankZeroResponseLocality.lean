import RWZ.LowFrequencyAmplitudeBankZeroResponseOrdered

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

private theorem inverse_seed_locality {w : ℝ → ℂ} (K : LowFrequencyAmplitudeOrderedKernel w)
    (g h : ℝ → ℂ) {X0 : ℝ} (hseed : ∀ X,X≤X0 → g X=h X) :
    lowFrequencyAmplitudeResolvent K.kernel g X0=lowFrequencyAmplitudeResolvent K.kernel h X0 := by
  have hn (n : ℕ) : ∀ X : ℝ,X≤X0 →
      lowFrequencyAmplitudeResolventTerm K.kernel g n X=lowFrequencyAmplitudeResolventTerm K.kernel h n X := by
    induction n with
    | zero =>
      intro X hX
      exact hseed X hX
    | succ n ih =>
      intro X hX
      change (∫ u,K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel g n u)=
        ∫ u,K.kernel X u*lowFrequencyAmplitudeResolventTerm K.kernel h n u
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by
        dsimp only
        by_cases hXu : X≤u
        · rw [K.support X u hXu,zero_mul,zero_mul]
        · rw [ih u ((lt_of_not_ge hXu).le.trans hX)])
  unfold lowFrequencyAmplitudeResolvent
  exact tsum_congr (fun n => hn n X0 le_rfl)

/-- Actual zero inverse on a physical ray depends only on later seed
values. In particular, the arbitrary extension below the starting point
does not add a physical matching obligation. -/
theorem low_frequency_amplitude_actual_zero_response_locality (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {g h : ℝ → ℂ} {t : ℝ}
    (hseed : ∀ u,t≤u → g u=h u) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A σ g t=lowFrequencyAmplitudeActualNIAInverse ell 0 A σ h t := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  have he := inverse_seed_locality K (fun X => g (-X)) (fun X => h (-X))
    (X0:= -t) (fun X hX => hseed (-X) (by linarith))
  simpa only [hK,lowFrequencyAmplitudeActualNIAInverse] using he

theorem low_frequency_amplitude_actual_zero_response_clamp_seed (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (g : ℝ → ℂ) {t : ℝ} (ht : 0≤t) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A σ (fun u => g (max u 0)) t=
      lowFrequencyAmplitudeActualNIAInverse ell 0 A σ g t := by
  apply low_frequency_amplitude_actual_zero_response_locality ell hell hA hσ
  intro u hu
  rw [max_eq_left (ht.trans hu)]

end RWZ
