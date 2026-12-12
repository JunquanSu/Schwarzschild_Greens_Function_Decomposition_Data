import RWZ.LowFrequencyBranchFirstUniformFirst

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter MeasureTheory
open scoped Topology

/-- An actual frequency-independent inverse-square majorant, uniform in
EVERY finite start t>=0, for the same E0-weighted nonzero density. -/
theorem actual_density_common_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ,0<C ∧
      (∀ t u : ℝ,0≤t → t≤u → ‖Forcing.zeroProfileDensity ell 0 A σ t u‖≤C/(1+u)^2) ∧
      ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ t u : ℝ,0≤t → t≤u →
        ‖Forcing.zeroProfileDensity ell ν A σ t u‖≤C/(1+u)^2 := by
  obtain ⟨B,hB,hkernel⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  obtain ⟨D,hD,hres⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  obtain ⟨E,hE,hzero⟩ := Frequency.actual_zero_ratio_uniform_bound ell hell hA hσ
  have he : ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ t u : ℝ,0≤t → t≤u →
      ‖Forcing.zeroProfileDensity ell ν A σ t u‖≤(B*D*E)/(1+u)^2 := by
    filter_upwards [hkernel,hres] with ν hk hr
    intro t u ht htu
    have hu : 0≤u := ht.trans htu
    have hut : 0≤u-t := sub_nonneg.mpr htu
    have hkb := hk σ hσ t u ht
    rw [max_eq_left (sub_nonneg.mpr htu)] at hkb
    rw [Forcing.zeroProfileDensity,norm_mul,norm_mul]
    calc
      _ ≤ (B*(u-t))*(D/(1+u)^3)*E :=
        mul_le_mul (mul_le_mul hkb (hr u hu) (norm_nonneg _) (by positivity))
          (hzero u hu) (norm_nonneg _) (by positivity)
      _ ≤ (B*(1+u))*(D/(1+u)^3)*E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : u-t≤1+u) hB.le) (by positivity)) hE.le
      _ = _ := by field_simp [show 1+u≠0 by linarith];ring
  refine ⟨B*D*E,by positivity,?_,he⟩
  intro t u ht htu
  have hlim : Tendsto (fun ν : ℝ => Forcing.zeroProfileDensity ell ν A σ t u) (𝓝[>] 0)
      (𝓝 (Forcing.zeroProfileDensity ell 0 A σ t u)) :=
    ((low_frequency_amplitude_actual_vertical_kernel_tendsto ell hell hA hσ ht u).mul
      ((low_frequency_amplitude_vertical_R_frequency_continuousAt_zero ell A σ u).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).mul_const _
  apply le_of_tendsto hlim.norm
  filter_upwards [he] with ν hν
  exact hν t u ht htu

theorem inverse_square_density_tail {f : ℝ→ℂ} {C t T : ℝ}
    (ht : 0≤t) (htT : t≤T) (hc : ContinuousOn f (Ioi T))
    (hb : ∀ u : ℝ,T<u → ‖f u‖≤C/(1+u)^2) :
    IntegrableOn f (Ioi T) ∧ ‖∫ u : ℝ in Ioi T,f u‖≤C/(1+T) := by
  have hT : 0≤T := ht.trans htT
  have hw : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi T) := by
    simpa only [mul_one_div] using (inverse_square_tail hT).1.const_mul C
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T),‖f u‖≤C/(1+u)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hb u hu
  refine ⟨hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi) hle,?_⟩
  have h := norm_integral_le_of_norm_le hw hle
  rw [show (fun u : ℝ => C/(1+u)^2)=(fun u => C*(1/(1+u)^2)) by funext;ring,
    integral_const_mul,(inverse_square_tail hT).2] at h
  simpa only [mul_one_div] using h

/-- Both ordinary actual tails admit the same uniform norm bound at
every cutoff T>=t, including T proportional to 1/nu. -/
theorem actual_density_uniform_tails (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ t T : ℝ,0≤t → t≤T →
      (IntegrableOn (Forcing.zeroProfileDensity ell ν A σ t) (Ioi T) ∧
        ‖∫ u : ℝ in Ioi T,Forcing.zeroProfileDensity ell ν A σ t u‖≤C/(1+T)) ∧
      (IntegrableOn (Forcing.zeroProfileDensity ell 0 A σ t) (Ioi T) ∧
        ‖∫ u : ℝ in Ioi T,Forcing.zeroProfileDensity ell 0 A σ t u‖≤C/(1+T)) := by
  obtain ⟨C,hC,hzero,hbound⟩ := actual_density_common_bound ell hell hA hσ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hb hK hreg
  intro t T ht htT
  have hE := low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ
  have hcν : Continuous (Forcing.zeroProfileDensity ell ν A σ t) := ((hK t).mul hreg.2.2.1).mul hE
  constructor
  · exact inverse_square_density_tail ht htT hcν.continuousOn
      (fun u hu => hb t u ht (htT.trans hu.le))
  · exact inverse_square_density_tail ht htT
      (Matched.actual_zero_profile_density_continuous ell hell hA hσ t).continuousOn
      (fun u hu => hzero t u ht (htT.trans hu.le))

end RWZ.LowFrequencyBranchFirst.Uniform
