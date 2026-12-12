import RWZ.LowFrequencyAmplitudeOriginParity

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_actual_origin_parity_projective_data (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℂ, C ≠ 0 ∧ (∀ X : ℝ,
      Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state p ell σ (-(ν:ℂ)) X) (𝓝[>] 0)
        (𝓝 (C • lowFrequencyActualStaticUPState p ell X))) ∧
      Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*ContinuedUP.fullW p ell hell σ (-(ν:ℂ)))
        (𝓝[>] 0) (𝓝 (-C*(staticInfinityNormalization ell:ℂ))) := by
  obtain ⟨C,hC,hstate⟩ := low_frequency_amplitude_actual_origin_parity_states ell hell hσ
  refine ⟨C,hC,hstate p,?_⟩
  have ht : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hh := (low_frequency_actual_horizon_static_limit p ell hell 1).comp ht
  change Tendsto (fun ν : ℝ => ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value 1,
    deriv (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value 1)) _ _ at hh
  have hu := hstate p 1
  have h := (hh.fst_nhds.mul hu.snd_nhds).sub (hu.fst_nhds.mul hh.snd_nhds)
  have hw := congrArg (fun x : ℝ => (x:ℂ)) (static_infinity_actual_wronskian p ell hell 1)
  push_cast at hw
  have he : (staticInfinityHorizon p ell 1:ℂ)*(C*(((deriv (staticInfinityMode p ell) 1:ℝ):ℂ)))-
      (C*(staticInfinityMode p ell 1:ℂ))*(((deriv (staticInfinityHorizon p ell) 1:ℝ):ℂ)) =
        -C*(staticInfinityNormalization ell:ℂ) := by
    linear_combination C*hw
  change Tendsto (fun ν : ℝ => (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value 1*
      ((-(ν:ℂ))^ell*ContinuedUP.first p ell σ (-(ν:ℂ)) 1)-
      ((-(ν:ℂ))^ell*ContinuedUP.value p ell σ (-(ν:ℂ)) 1)*
        deriv (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value 1) _ _ at h
  dsimp only [lowFrequencyActualStaticUPState,Prod.smul_mk,Prod.fst,Prod.snd,smul_eq_mul] at h
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun ν => by
    dsimp only
    rw [ContinuedUP.fullW_at p ell hell σ (-(ν:ℂ)) 1]
    dsimp [wronskian]
    ring)

theorem low_frequency_amplitude_actual_origin_parity_fullW_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ContinuedUP.fullW p ell hell σ (-(ν:ℂ)) ≠ 0 := by
  obtain ⟨C,hC,hstate,hw⟩ := low_frequency_amplitude_actual_origin_parity_projective_data p ell hell hσ
  have hn : -C*(staticInfinityNormalization ell:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hC)
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  filter_upwards [hw.eventually_ne hn] with ν hν
  exact (mul_ne_zero_iff.mp hν).2

/-- Both ordinary rows of the actual W-normalized UP have the SAME
static limit for RW/Z and both NIA banks; no absolute normalization premise. -/
theorem low_frequency_amplitude_actual_origin_parity_quotient_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun ν : ℝ => (ContinuedUP.value p ell σ (-(ν:ℂ)) X/ContinuedUP.fullW p ell hell σ (-(ν:ℂ)),
      ContinuedUP.first p ell σ (-(ν:ℂ)) X/ContinuedUP.fullW p ell hell σ (-(ν:ℂ)))) (𝓝[>] 0)
      (𝓝 (-((staticInfinityMode p ell X/staticInfinityNormalization ell:ℝ):ℂ),
        -((deriv (staticInfinityMode p ell) X/staticInfinityNormalization ell:ℝ):ℂ))) := by
  obtain ⟨C,hC,hstate,hw⟩ := low_frequency_amplitude_actual_origin_parity_projective_data p ell hell hσ
  have hn : -C*(staticInfinityNormalization ell:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hC)
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  have hcancel (z : ℂ) : C*z/(-C*(staticInfinityNormalization ell:ℂ)) = -z/(staticInfinityNormalization ell:ℂ) := by
    field_simp [hC,Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne']
    ring
  have h0 := (hstate X).fst_nhds.div hw hn
  have h1 := (hstate X).snd_nhds.div hw hn
  change Tendsto (fun ν : ℝ => ((-(ν:ℂ))^ell*ContinuedUP.value p ell σ (-(ν:ℂ)) X)/
    ((-(ν:ℂ))^ell*ContinuedUP.fullW p ell hell σ (-(ν:ℂ)))) _
      (𝓝 ((C*(staticInfinityMode p ell X:ℂ))/(-C*(staticInfinityNormalization ell:ℂ)))) at h0
  change Tendsto (fun ν : ℝ => ((-(ν:ℂ))^ell*ContinuedUP.first p ell σ (-(ν:ℂ)) X)/
    ((-(ν:ℂ))^ell*ContinuedUP.fullW p ell hell σ (-(ν:ℂ)))) _
      (𝓝 ((C*(((deriv (staticInfinityMode p ell) X:ℝ):ℂ)))/(-C*(staticInfinityNormalization ell:ℂ)))) at h1
  rw [hcancel] at h0 h1
  have h := h0.prodMk_nhds h1
  push_cast at h ⊢
  simp only [neg_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_actual_origin_parity_fullW_nonzero p ell hell hσ]
    with ν hν hW
  have hs : (-(ν:ℂ))^ell ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
  apply Prod.ext <;> dsimp only <;> field_simp [hs,hW] <;> ring

/-- Full physical Green has the SAME static limit on RW/Z and both NIA
banks. The derived nonzero outgoing scalar cancels from the true quotient. -/
theorem low_frequency_amplitude_actual_origin_parity_green_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    Tendsto (fun ν : ℝ => ContinuedUP.green p ell hell σ (-(ν:ℂ)) X Y) (𝓝[>] 0)
      (𝓝 (staticInfinityGreen p ell hell X Y)) := by
  have ht : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hh := ((low_frequency_actual_horizon_static_limit p ell hell (min X Y)).comp ht).fst_nhds
  change Tendsto (fun ν : ℝ => (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value (min X Y)) _ _ at hh
  have h := hh.mul (low_frequency_amplitude_actual_origin_parity_quotient_rows p ell hell hσ (max X Y)).fst_nhds
  have he : (staticInfinityHorizon p ell (min X Y):ℂ)*
      (-((staticInfinityMode p ell (max X Y)/staticInfinityNormalization ell:ℝ):ℂ)) =
        staticInfinityGreen p ell hell X Y := by
    rw [static_infinity_green_formula]
    push_cast
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun ν => by
    dsimp only
    rw [ContinuedUP.green_quotient]
    ring)

theorem low_frequency_amplitude_actual_origin_parity_green_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ‖ContinuedUP.green p ell hell σ (-(ν:ℂ)) X Y‖ ≤
      ‖staticInfinityGreen p ell hell X Y‖+1 :=
  (low_frequency_amplitude_actual_origin_parity_green_limit p ell hell hσ X Y).norm.eventually
    (eventually_le_nhds (by linarith : ‖staticInfinityGreen p ell hell X Y‖ <
      ‖staticInfinityGreen p ell hell X Y‖+1))

theorem low_frequency_amplitude_actual_origin_parity_green_jump_zero (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X Y : ℝ) :
    Tendsto (fun ν : ℝ => ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y-
      ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y) (𝓝[>] 0) (𝓝 0) := by
  simpa only [sub_self] using
    (low_frequency_amplitude_actual_origin_parity_green_limit p ell hell (σ:=1) (Or.inl rfl) X Y).sub
      (low_frequency_amplitude_actual_origin_parity_green_limit p ell hell (σ:= -1) (Or.inr rfl) X Y)

end RWZ
