import RWZ.LowFrequencyAmplitudeBankResolventLogLinearity

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- The zero-frequency response to a common constant log/phase forcing
is c times the SAME actual zero ratio E0, not the constant c. -/
theorem low_frequency_amplitude_actual_zero_inverse_constant (ell : ℕ) (A σ t : ℝ) (c : ℂ) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A σ (fun _ => c) t=
      c*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t := by
  simp only [lowFrequencyAmplitudeActualNIAInverse,low_frequency_amplitude_resolvent_const_seed,
    lowFrequencyAmplitudeVerticalZeroRatio]

theorem low_frequency_amplitude_actual_NIA_inverse_constant (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0≤t → ∀ c : ℂ,
      lowFrequencyAmplitudeActualNIAInverse ell ν A σ (fun _ => c) t=
        c*lowFrequencyAmplitudeVerticalE ell ν A σ t := by
  filter_upwards [low_frequency_amplitude_actual_NIA_inverse_unit ell hell hA hσ] with ν hν t ht c
  have hu := hν t ht
  dsimp only [lowFrequencyAmplitudeActualNIAInverse] at hu ⊢
  rw [low_frequency_amplitude_resolvent_one] at hu
  rw [low_frequency_amplitude_resolvent_const_seed,hu]

theorem low_frequency_amplitude_actual_NIA_inverse_mul (ell : ℕ) (ν A σ : ℝ)
    (g : ℝ → ℂ) (c : ℂ) (t : ℝ) :
    lowFrequencyAmplitudeActualNIAInverse ell ν A σ (fun u => c*g u) t=
      c*lowFrequencyAmplitudeActualNIAInverse ell ν A σ g t := by
  exact low_frequency_amplitude_resolvent_mul_seed _ _ c (-t)

theorem low_frequency_amplitude_actual_NIA_inverse_add (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ g h : ℝ → ℂ, Continuous g → Continuous h →
      ∀ D E : ℝ, 0≤D → 0≤E → (∀ u, ‖g u‖≤D) → (∀ u, ‖h u‖≤E) → ∀ t : ℝ,
        lowFrequencyAmplitudeActualNIAInverse ell ν A σ (fun u => g u+h u) t=
          lowFrequencyAmplitudeActualNIAInverse ell ν A σ g t+lowFrequencyAmplitudeActualNIAInverse ell ν A σ h t := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  filter_upwards [he] with ν hν g h hg hh D E hD hE hgb hhb t
  obtain ⟨K,hK,hi⟩ := hν
  have h := congrFun (low_frequency_amplitude_resolvent_add_seed K
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C)
    (hg.comp continuous_neg) (hh.comp continuous_neg) hD hE (fun X => hgb (-X)) (fun X => hhb (-X))) (-t)
  simpa only [hK,lowFrequencyAmplitudeActualNIAInverse] using h

/-- Actual NIA inverse action is continuous on log-dominated source
families. Kernel continuity/common L1/log moment are all automatic physical
inputs; only source continuity, domination and its pointwise limit remain
functional inputs for the later ACTUAL forcing-asymptotic consumer. -/
theorem low_frequency_amplitude_actual_NIA_inverse_log_limit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1)
    {g : ℝ → ℝ → ℂ} {g0 : ℝ → ℂ} {D : ℝ} (hD : 0≤D)
    (hg : ∀ᶠ ν : ℝ in 𝓝[>] 0, Continuous (g ν) ∧ ∀ u, ‖g ν u‖≤D*lowFrequencyAmplitudeResolventLogWeight u)
    (hg0 : Continuous g0) (hb0 : ∀ u, ‖g0 u‖≤D*lowFrequencyAmplitudeResolventLogWeight u)
    (hglim : ∀ u, Tendsto (fun ν => g ν u) (𝓝[>] 0) (𝓝 (g0 u))) (t : ℝ) :
    Tendsto (fun ν => lowFrequencyAmplitudeActualNIAInverse ell ν A σ (g ν) t) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeActualNIAInverse ell 0 A σ g0 t)) := by
  classical
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  have hz := low_frequency_amplitude_vertical_zero_interaction_regular ell (σ:=σ) hA
  have hb (X u : ℝ) : ‖lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X u‖≤
      ‖lowFrequencyAmplitudeVerticalWeight C u‖ := by
    apply le_of_tendsto (low_frequency_amplitude_actual_vertical_interaction_tendsto ell hell hA hσ X u).norm
    filter_upwards [he] with ν hν
    obtain ⟨K,hK,hi⟩ := hν
    rw [←hK]
    exact K.bound X u
  let K0 : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C) := {
    kernel := lowFrequencyAmplitudeVerticalInteraction ell 0 A σ
    row := hz.1
    column := hz.2
    support := fun X u hXu => by
      unfold lowFrequencyAmplitudeVerticalInteraction
      rw [low_frequency_amplitude_vertical_kernel_zero ell 0 A σ ((neg_le_neg hXu).trans (le_max_left _ _))]
      simp
    bound := hb }
  let good : ℝ → Prop := fun ν => ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
    K.kernel=lowFrequencyAmplitudeVerticalInteraction ell ν A σ
  let K : ℝ → LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C) :=
    fun ν => if h : good ν then Classical.choose h else K0
  have hgood : ∀ᶠ ν : ℝ in 𝓝[>] 0, good ν := by
    filter_upwards [he] with ν hν
    obtain ⟨K,hK,hi⟩ := hν
    exact ⟨K,hK⟩
  have hke : ∀ᶠ ν : ℝ in 𝓝[>] 0, (K ν).kernel=lowFrequencyAmplitudeVerticalInteraction ell ν A σ := by
    filter_upwards [hgood] with ν hν
    simpa only [K,dif_pos hν] using Classical.choose_spec hν
  have hklim (X u : ℝ) : Tendsto (fun ν => (K ν).kernel X u) (𝓝[>] 0) (𝓝 (K0.kernel X u)) := by
    apply (low_frequency_amplitude_actual_vertical_interaction_tendsto ell hell hA hσ X u).congr'
    filter_upwards [hke] with ν hν
    exact congrFun (congrFun hν X) u |>.symm
  have hseed : ∀ᶠ ν : ℝ in 𝓝[>] 0, Continuous (fun X => g ν (-X)) ∧
      ∀ X, ‖g ν (-X)‖≤D*lowFrequencyAmplitudeResolventLogWeight X := by
    filter_upwards [hg] with ν hν
    refine ⟨hν.1.comp continuous_neg,fun X => ?_⟩
    simpa only [lowFrequencyAmplitudeResolventLogWeight,abs_neg] using hν.2 (-X)
  have hb0' (X : ℝ) : ‖g0 (-X)‖≤D*lowFrequencyAmplitudeResolventLogWeight X := by
    simpa only [lowFrequencyAmplitudeResolventLogWeight,abs_neg] using hb0 (-X)
  have h := low_frequency_amplitude_resolvent_log_tendsto K K0
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C)
    (low_frequency_amplitude_resolvent_log_moment hC) hD hseed (hg0.comp continuous_neg) hb0' hklim
    (fun X => hglim (-X)) (-t)
  apply h.congr'
  filter_upwards [hke] with ν hν
  simp only [hν,lowFrequencyAmplitudeActualNIAInverse]

end RWZ
