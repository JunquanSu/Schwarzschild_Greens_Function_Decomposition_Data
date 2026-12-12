import RWZ.LowFrequencyAmplitudeParityInput

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- The static decaying modes obey the same normalized Darboux rows.
Obtained from actual positive-axis quotient limits, without an amplitude
or matching assumption. Only the actual anchor is needed by the consumer. -/
theorem low_frequency_amplitude_static_parity_anchor (ell : ℕ) (hell : 2 ≤ ell) :
    (darbouxGamma (multipoleL ell):ℂ)*(staticInfinityMode .polar ell 1:ℂ) =
      (((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))+
        physicalDarbouxU (multipoleL ell) 1*(staticInfinityMode .axial ell 1:ℂ) ∧
    (darbouxGamma (multipoleL ell):ℂ)*(((deriv (staticInfinityMode .polar ell) 1:ℝ):ℂ)) =
      (physicalDarbouxU (multipoleL ell) 1^2-(darbouxGamma (multipoleL ell):ℂ)^2)*
        (staticInfinityMode .axial ell 1:ℂ)+
        physicalDarbouxU (multipoleL ell) 1*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ)) := by
  let γ : ℂ := darbouxGamma (multipoleL ell)
  let U := physicalDarbouxU (multipoleL ell) 1
  have hR := low_frequency_actual_up_quotient_state_limit .axial ell hell (σ:=1) (Or.inl rfl) 1
  have hZ := low_frequency_actual_up_quotient_state_limit .polar ell hell (σ:=1) (Or.inl rfl) 1
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hγ := (tendsto_const_nhds (x:=γ)).sub ht
  simp only [sub_zero] at hγ
  have hcoeff := (tendsto_const_nhds (x:=U^2-γ^2)).add (ht.pow 2)
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at hcoeff
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (γ-(s:ℂ))*(ContinuedUP.value .polar ell 1 (s:ℂ) 1/ContinuedUP.fullW .polar ell hell 1 (s:ℂ)) =
        ContinuedUP.first .axial ell 1 (s:ℂ) 1/ContinuedUP.fullW .axial ell hell 1 (s:ℂ)+
          U*(ContinuedUP.value .axial ell 1 (s:ℂ) 1/ContinuedUP.fullW .axial ell hell 1 (s:ℂ)) ∧
      (γ-(s:ℂ))*(ContinuedUP.first .polar ell 1 (s:ℂ) 1/ContinuedUP.fullW .polar ell hell 1 (s:ℂ)) =
        (U^2-γ^2+(s:ℂ)^2)*(ContinuedUP.value .axial ell 1 (s:ℂ) 1/ContinuedUP.fullW .axial ell hell 1 (s:ℂ))+
          U*(ContinuedUP.first .axial ell 1 (s:ℂ) 1/ContinuedUP.fullW .axial ell hell 1 (s:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hu := low_frequency_amplitude_up_anchor_closed ell hell (σ:=1) (s:=(s:ℂ))
      (Or.inl rfl) (Complex.ofReal_ne_zero.mpr hs.ne')
        (by simp [damping,speed,Complex.mul_re])
    rw [low_frequency_amplitude_fullW_positive_parity ell hell (Or.inl rfl) hs]
    constructor
    · rw [←mul_div_assoc,hu.1]
      ring
    · rw [←mul_div_assoc,hu.2]
      ring
  have h0 := tendsto_nhds_unique ((hγ.mul hZ.fst_nhds).congr' (he.mono fun _ h => h.1))
    (hR.snd_nhds.add (hR.fst_nhds.const_mul U))
  have h1 := tendsto_nhds_unique ((hγ.mul hZ.snd_nhds).congr' (he.mono fun _ h => h.2))
    ((hcoeff.mul hR.fst_nhds).add (hR.snd_nhds.const_mul U))
  have hK : (staticInfinityNormalization ell:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne'
  push_cast at h0 h1
  field_simp [hK] at h0 h1
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 hK)
    linear_combination -h0
  · apply mul_right_cancel₀ (pow_ne_zero 2 hK)
    linear_combination -h1

end RWZ
