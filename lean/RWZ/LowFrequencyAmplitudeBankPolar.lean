import RWZ.LowFrequencyAmplitudeBankAnchor

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual Darboux transfer of the whole compatible-bank leading state. -/
theorem low_frequency_amplitude_bank_actual_polar_anchor_limit (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun s : ℂ => s^ell • ContinuedUP.state .polar ell σ s 1)
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .polar ell 1)) := by
  let γ : ℂ := darbouxGamma (multipoleL ell)
  let U := physicalDarbouxU (multipoleL ell) 1
  let L := lowFrequencyAmplitudeBankFilter σ
  have ht : Tendsto (fun s : ℂ => s) L (𝓝 0) := low_frequency_amplitude_bank_frequency_zero σ
  have hγ := (tendsto_const_nhds (x:=γ)).sub ht
  simp only [sub_zero] at hγ
  have hγ0 : γ ≠ 0 := static_polar_gamma_ne_zero (multipole_L_bound ell hell)
  have hγne := hγ.eventually_ne hγ0
  have hr := low_frequency_amplitude_bank_actual_rw_anchor_limit ell hell hσ
  have hv : Tendsto (fun a : ℂ => a^ell*ContinuedUP.value .axial ell σ a 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell 1:ℂ))) := hr.fst_nhds
  have hd : Tendsto (fun a : ℂ => a^ell*ContinuedUP.first .axial ell σ a 1) L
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
  have hvz : Tendsto (fun a : ℂ => a^ell*ContinuedUP.value .polar ell σ a 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode .polar ell 1:ℂ))) := by
    apply h0.congr'
    filter_upwards [hγne,self_mem_nhdsWithin] with a ha hbank
    have hu := low_frequency_amplitude_up_anchor_closed ell hell hσ hbank.1 hbank.2
    apply (div_eq_iff ha).mpr
    dsimp only
    linear_combination -(a^ell)*hu.1
  have hdz : Tendsto (fun a : ℂ => a^ell*ContinuedUP.first .polar ell σ a 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .polar ell) 1:ℝ):ℂ)))) := by
    apply h1.congr'
    filter_upwards [hγne,self_mem_nhdsWithin] with a ha hbank
    have hu := low_frequency_amplitude_up_anchor_closed ell hell hσ hbank.1 hbank.2
    apply (div_eq_iff ha).mpr
    dsimp only
    linear_combination -(a^ell)*hu.2
  exact hvz.prodMk_nhds hdz

end RWZ
