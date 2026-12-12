import RWZ.LowFrequencyAmplitudeBankWronskian

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_bank_actual_quotient_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : ℂ =>
      (ContinuedUP.value p ell σ a X/ContinuedUP.fullW p ell hell σ a,
       ContinuedUP.first p ell σ a X/ContinuedUP.fullW p ell hell σ a))
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (-((staticInfinityMode p ell X/staticInfinityNormalization ell:ℝ):ℂ),
        -((deriv (staticInfinityMode p ell) X/staticInfinityNormalization ell:ℝ):ℂ))) := by
  have hC : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have hK : (staticInfinityNormalization ell:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne'
  have hn : -lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hC) hK
  have hcancel (z : ℂ) : lowFrequencyActualUPConstant ell*z/
      (-lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ))=
      -z/(staticInfinityNormalization ell:ℂ) := by field_simp [hC,hK]; ring
  have hu := low_frequency_amplitude_bank_actual_state_limit p ell hell hσ X
  have hw := low_frequency_amplitude_bank_actual_fullW_limit p ell hell hσ
  have h0 := hu.fst_nhds.div hw hn
  have h1 := hu.snd_nhds.div hw hn
  dsimp only [lowFrequencyActualStaticUPState,Prod.smul_mk,Prod.fst,Prod.snd,smul_eq_mul] at h0 h1
  rw [hcancel] at h0 h1
  have h := h0.prodMk_nhds h1
  push_cast at h ⊢
  simp only [neg_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    low_frequency_amplitude_bank_actual_fullW_eventually_ne_zero p ell hell hσ] with a ha hW
  have hs := pow_ne_zero ell ha.1
  apply Prod.ext <;> dsimp only [ContinuedUP.value,ContinuedUP.first] <;> field_simp [hs,hW] <;> ring

/-- Genuine complex-sector FULL Green static limit, not inferred from an
axis limit. The actual v2 sector amplitude and actual horizon disk are the
inputs; the unknown UP scaling cancels from the source-normalized quotient. -/
theorem low_frequency_amplitude_bank_actual_green_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    Tendsto (fun a : ℂ => ContinuedUP.green p ell hell σ a X Y)
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (staticInfinityGreen p ell hell X Y)) := by
  have ht : Tendsto (fun s : ℂ => s) (lowFrequencyAmplitudeBankFilter σ) (𝓝 0) :=
    low_frequency_amplitude_bank_frequency_zero σ
  have hh := ((low_frequency_actual_horizon_static_limit p ell hell (min X Y)).comp ht).fst_nhds
  change Tendsto (fun a : ℂ =>
    (ContinuedUP.incoming p ell hell a).value (min X Y)) _ _ at hh
  have h := hh.mul (low_frequency_amplitude_bank_actual_quotient_rows p ell hell hσ (max X Y)).fst_nhds
  have he : (staticInfinityHorizon p ell (min X Y):ℂ)*
      (-((staticInfinityMode p ell (max X Y)/staticInfinityNormalization ell:ℝ):ℂ))=
        staticInfinityGreen p ell hell X Y := by
    rw [static_infinity_green_formula]
    push_cast
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun a => by dsimp only; rw [ContinuedUP.green_quotient]; ring)

theorem low_frequency_amplitude_bank_actual_green_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    ∀ᶠ a : ℂ in
      lowFrequencyAmplitudeBankFilter σ, ‖ContinuedUP.green p ell hell σ a X Y‖ ≤
          ‖staticInfinityGreen p ell hell X Y‖+1 :=
  (low_frequency_amplitude_bank_actual_green_limit p ell hell hσ X Y).norm.eventually
    (eventually_le_nhds (by linarith : ‖staticInfinityGreen p ell hell X Y‖ <
      ‖staticInfinityGreen p ell hell X Y‖+1))

end RWZ
