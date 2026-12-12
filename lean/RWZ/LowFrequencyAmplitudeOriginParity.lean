import RWZ.LowFrequencyAmplitudeOriginProjective

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual negative-frequency leading states on both parities lie on the
SAME nonzero static line. The common scalar is derived from actual Jost
matching; its numerical/absolute value is not a hypothesis or conclusion. -/
theorem low_frequency_amplitude_actual_origin_parity_states (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (p : Parity) (X : ℝ),
      Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state p ell σ (-(ν:ℂ)) X) (𝓝[>] 0)
        (𝓝 (C • lowFrequencyActualStaticUPState p ell X)) := by
  obtain ⟨C,hC,hline⟩ := low_frequency_amplitude_actual_origin_static_line_nonzero ell hell hσ
  have hr (X : ℝ) : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) X)
      (𝓝[>] 0) (𝓝 (C • lowFrequencyActualStaticUPState .axial ell X)) := by
    simpa only [hline X] using low_frequency_amplitude_actual_origin_state_limit ell hell hσ X
  let γ : ℂ := darbouxGamma (multipoleL ell)
  let U := physicalDarbouxU (multipoleL ell) 1
  have ht : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hγ := (tendsto_const_nhds (x:=γ)).sub ht
  simp only [sub_zero] at hγ
  have hγ0 : γ ≠ 0 := static_polar_gamma_ne_zero (multipole_L_bound ell hell)
  have hγne := hγ.eventually_ne hγ0
  have hv : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*ContinuedUP.value .axial ell σ (-(ν:ℂ)) 1)
      (𝓝[>] 0) (𝓝 (C*(staticInfinityMode .axial ell 1:ℂ))) := (hr 1).fst_nhds
  have hd : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*ContinuedUP.first .axial ell σ (-(ν:ℂ)) 1)
      (𝓝[>] 0) (𝓝 (C*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ)))) := (hr 1).snd_nhds
  have hc := (tendsto_const_nhds (x:=U^2-γ^2)).add (ht.pow 2)
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at hc
  have h0 := (hd.add (hv.const_mul U)).div hγ hγ0
  have h1 := ((hc.mul hv).add (hd.const_mul U)).div hγ hγ0
  have hs := low_frequency_amplitude_static_parity_anchor ell hell
  have he0 : (C*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))+
      U*(C*(staticInfinityMode .axial ell 1:ℂ)))/γ = C*(staticInfinityMode .polar ell 1:ℂ) := by
    apply (div_eq_iff hγ0).mpr
    linear_combination -C*hs.1
  have he1 : ((U^2-γ^2)*(C*(staticInfinityMode .axial ell 1:ℂ))+
      U*(C*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))))/γ =
        C*(((deriv (staticInfinityMode .polar ell) 1:ℝ):ℂ)) := by
    apply (div_eq_iff hγ0).mpr
    linear_combination -C*hs.2
  rw [he0] at h0
  rw [he1] at h1
  have hz0 : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*ContinuedUP.value .polar ell σ (-(ν:ℂ)) 1)
      (𝓝[>] 0) (𝓝 (C*(staticInfinityMode .polar ell 1:ℂ))) := by
    apply h0.congr'
    filter_upwards [hγne,self_mem_nhdsWithin] with ν ha hν
    have hu := low_frequency_amplitude_up_anchor_closed ell hell hσ
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
      (by simp [damping,speed,Complex.mul_re])
    apply (div_eq_iff ha).mpr
    dsimp only
    linear_combination -((-(ν:ℂ))^ell)*hu.1
  have hz1 : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*ContinuedUP.first .polar ell σ (-(ν:ℂ)) 1)
      (𝓝[>] 0) (𝓝 (C*(((deriv (staticInfinityMode .polar ell) 1:ℝ):ℂ)))) := by
    apply h1.congr'
    filter_upwards [hγne,self_mem_nhdsWithin] with ν ha hν
    have hu := low_frequency_amplitude_up_anchor_closed ell hell hσ
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
      (by simp [damping,speed,Complex.mul_re])
    apply (div_eq_iff ha).mpr
    dsimp only
    linear_combination -((-(ν:ℂ))^ell)*hu.2
  have ha : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state .polar ell σ (-(ν:ℂ)) 1)
      (𝓝[>] 0) (𝓝 (C • lowFrequencyActualStaticUPState .polar ell 1)) := hz0.prodMk_nhds hz1
  refine ⟨C,hC,fun p X => ?_⟩
  cases p
  · exact hr X
  · have hP := ((physical_radial_propagator_entire
      (physical_potential_properties .polar ell hell).1 1 X).continuous.tendsto 0).comp ht
    have hc : Continuous (fun q : (RadialState →L[ℂ] RadialState) × RadialState => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have h := (hc.tendsto (physicalRadialPropagator (physicalPotential .polar ell) 0 1 X,
      C • lowFrequencyActualStaticUPState .polar ell 1)).comp (hP.prodMk_nhds ha)
    change Tendsto (fun ν : ℝ => physicalRadialPropagator (physicalPotential .polar ell) (-(ν:ℂ)) 1 X
      ((-(ν:ℂ))^ell • ContinuedUP.state .polar ell σ (-(ν:ℂ)) 1)) _ _ at h
    simp_rw [low_frequency_amplitude_scaled_state_transport] at h
    simpa only [map_smul,
      low_frequency_actual_static_up_transport .polar ell hell X] using h

end RWZ
