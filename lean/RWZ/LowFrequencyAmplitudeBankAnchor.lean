import RWZ.LowFrequencyAmplitudeBankFlux
import RWZ.LowFrequencyAmplitudeNormalizationComplex
import RWZ.LowFrequencyAmplitudeStaticParity

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_bank_actual_rw_ray_rows_limit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun s : ℂ => (s^ell*spatialJost .axial ell σ s (exteriorRayPoint A 0 σ t),
      s^ell*deriv (spatialJost .axial ell σ s) (exteriorRayPoint A 0 σ t)))
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (lowFrequencyActualUPConstant ell •
        (StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t),
          StaticInfinityComplex.first ell (exteriorRayPoint A 0 σ t)))) := by
  have h := (low_frequency_amplitude_bank_actual_value_profile_limit ell hell hA hσ ht).prodMk_nhds
    (low_frequency_amplitude_bank_actual_first_profile_limit ell hell hA hσ ht)
  rwa [low_frequency_amplitude_actual_zero_profile_complex_rows ell hell hA hσ ht] at h

theorem low_frequency_amplitude_bank_actual_rw_anchor_limit (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun s : ℂ => s^ell • ContinuedUP.state .axial ell σ s 1)
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell 1)) := by
  have h := low_frequency_amplitude_bank_actual_rw_ray_rows_limit ell hell
    (A:=1) (t:=0) (by norm_num) hσ (by norm_num)
  have hreal := StaticInfinityComplex.actual_real_rows ell hell (x:=1) (by norm_num)
  simp only [Complex.ofReal_one] at hreal
  simp only [exteriorRayPoint,zero_mul,mul_zero,Complex.ofReal_zero,Complex.ofReal_one,add_zero] at h
  rw [hreal.1,hreal.2] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [ContinuedUP.state_eq_spatial .axial ell hell hσ hs.1 hs.2 (by norm_num : (0:ℝ)<1)]
  simp only [Prod.smul_mk,smul_eq_mul,RightJost.value,RightJost.first,Complex.ofReal_one]

end RWZ
