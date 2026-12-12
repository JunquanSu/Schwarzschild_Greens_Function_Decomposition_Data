import RWZ.LowFrequencyAmplitudeStaticParity

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_actual_polar_anchor_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell • ContinuedUP.state .polar ell σ a.val 1)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .polar ell 1)) := by
  let γ : ℂ := darbouxGamma (multipoleL ell)
  let U := physicalDarbouxU (multipoleL ell) 1
  let L := 𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (damping a.val σ).re}]
    (lowFrequencyAmplitudeConeZero ell)
  have ht : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val) L (𝓝 0) :=
    (continuous_subtype_val.tendsto (lowFrequencyAmplitudeConeZero ell)).mono_left nhdsWithin_le_nhds
  have hγ := (tendsto_const_nhds (x:=γ)).sub ht
  simp only [sub_zero] at hγ
  have hγ0 : γ ≠ 0 := static_polar_gamma_ne_zero (multipole_L_bound ell hell)
  have hγne := hγ.eventually_ne hγ0
  have hr := low_frequency_amplitude_actual_rw_anchor_limit ell hell hσ
  have hv : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.value .axial ell σ a.val 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell 1:ℂ))) := hr.fst_nhds
  have hd : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.first .axial ell σ a.val 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ)))) := hr.snd_nhds
  have hc := (tendsto_const_nhds (x:=U^2-γ^2)).add (ht.pow 2)
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at hc
  have h0 := (hd.add (hv.const_mul U)).div hγ hγ0
  have h1 := ((hc.mul hv).add (hd.const_mul U)).div hγ hγ0
  have hs := low_frequency_amplitude_static_parity_anchor ell hell
  have he0 : (lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))+
      U*(lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell 1:ℂ)))/γ =
      lowFrequencyActualUPConstant ell*(staticInfinityMode .polar ell 1:ℂ) := by
    apply (div_eq_iff hγ0).mpr
    linear_combination -(lowFrequencyActualUPConstant ell)*hs.1
  have he1 : ((U^2-γ^2)*(lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell 1:ℂ))+
      U*(lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))))/γ =
      lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .polar ell) 1:ℝ):ℂ)) := by
    apply (div_eq_iff hγ0).mpr
    linear_combination -(lowFrequencyActualUPConstant ell)*hs.2
  rw [he0] at h0
  rw [he1] at h1
  have hvz : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.value .polar ell σ a.val 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode .polar ell 1:ℂ))) := by
    apply h0.congr'
    filter_upwards [hγne,self_mem_nhdsWithin] with a ha hbank
    have hu := low_frequency_amplitude_up_anchor_closed ell hell hσ hbank.1 hbank.2
    apply (div_eq_iff ha).mpr
    dsimp only
    linear_combination -(a.val^ell)*hu.1
  have hdz : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.first .polar ell σ a.val 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .polar ell) 1:ℝ):ℂ)))) := by
    apply h1.congr'
    filter_upwards [hγne,self_mem_nhdsWithin] with a ha hbank
    have hu := low_frequency_amplitude_up_anchor_closed ell hell hσ hbank.1 hbank.2
    apply (div_eq_iff ha).mpr
    dsimp only
    linear_combination -(a.val^ell)*hu.2
  exact hvz.prodMk_nhds hdz

end RWZ
