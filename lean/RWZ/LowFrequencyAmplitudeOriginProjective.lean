import RWZ.LowFrequencyAmplitudeOriginNonzero
import RWZ.LowFrequencyActualProjective

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_actual_origin_static_line_nonzero (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ X : ℝ, lowFrequencyAmplitudeOriginState ell σ X=
      C • lowFrequencyActualStaticUPState .axial ell X := by
  obtain ⟨C,hC⟩ := low_frequency_amplitude_actual_origin_static_line ell hell hσ
  refine ⟨C,?_,hC⟩
  intro hz
  have he := hC 1
  simp only [hz,zero_smul,lowFrequencyAmplitudeOriginState,physical_radial_propagator_initial,
    ContinuousLinearMap.id_apply] at he
  exact low_frequency_amplitude_actual_origin_anchor_nonzero ell hell hσ he

/-- Actual NIA projective data: the unknown static scalar is PROVED
nonzero and the actual full W has its corresponding nonzero scaled limit. -/
theorem low_frequency_amplitude_actual_origin_projective_data (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℂ, C ≠ 0 ∧ (∀ X : ℝ, lowFrequencyAmplitudeOriginState ell σ X=
      C • lowFrequencyActualStaticUPState .axial ell X) ∧
      Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*ContinuedUP.fullW .axial ell hell σ (-(ν:ℂ)))
        (𝓝[>] 0) (𝓝 (-C*(staticInfinityNormalization ell:ℂ))) := by
  obtain ⟨C,hC,hline⟩ := low_frequency_amplitude_actual_origin_static_line_nonzero ell hell hσ
  refine ⟨C,hC,hline,?_⟩
  have ht : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hh := (low_frequency_actual_horizon_static_limit .axial ell hell 1).comp ht
  change Tendsto (fun ν : ℝ => ((ContinuedUP.incoming .axial ell hell (-(ν:ℂ))).value 1,
    deriv (ContinuedUP.incoming .axial ell hell (-(ν:ℂ))).value 1)) _ _ at hh
  have hu := low_frequency_amplitude_actual_origin_state_limit ell hell hσ 1
  rw [hline 1] at hu
  have h := (hh.fst_nhds.mul hu.snd_nhds).sub (hu.fst_nhds.mul hh.snd_nhds)
  have hw := congrArg (fun x : ℝ => (x:ℂ)) (static_infinity_actual_wronskian .axial ell hell 1)
  push_cast at hw
  have he : (staticInfinityHorizon .axial ell 1:ℂ)*
      (C*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ)))-
      (C*(staticInfinityMode .axial ell 1:ℂ))*(((deriv (staticInfinityHorizon .axial ell) 1:ℝ):ℂ)) =
        -C*(staticInfinityNormalization ell:ℂ) := by
    linear_combination C*hw
  change Tendsto (fun ν : ℝ => (ContinuedUP.incoming .axial ell hell (-(ν:ℂ))).value 1*
      ((-(ν:ℂ))^ell*ContinuedUP.first .axial ell σ (-(ν:ℂ)) 1)-
      ((-(ν:ℂ))^ell*ContinuedUP.value .axial ell σ (-(ν:ℂ)) 1)*
        deriv (ContinuedUP.incoming .axial ell hell (-(ν:ℂ))).value 1) _ _ at h
  dsimp only [lowFrequencyActualStaticUPState,Prod.smul_mk,Prod.fst,Prod.snd,smul_eq_mul] at h
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun ν => by
    dsimp only
    rw [ContinuedUP.fullW_at .axial ell hell σ (-(ν:ℂ)) 1]
    dsimp [wronskian]
    ring)

theorem low_frequency_amplitude_actual_origin_fullW_nonzero (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ContinuedUP.fullW .axial ell hell σ (-(ν:ℂ)) ≠ 0 := by
  obtain ⟨C,hC,hline,hw⟩ := low_frequency_amplitude_actual_origin_projective_data ell hell hσ
  have hn : -C*(staticInfinityNormalization ell:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hC)
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  filter_upwards [hw.eventually_ne hn] with ν hν
  exact (mul_ne_zero_iff.mp hν).2

/-- Actual BOTH-bank W-normalized UP tends to the SAME established static
mode. The physically derived nonzero scalar cancels. No absolute matching
coefficient, common branch jet, or qN strength is assumed or concluded. -/
theorem low_frequency_amplitude_actual_origin_up_quotient_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun ν : ℝ => ContinuedUP.value .axial ell σ (-(ν:ℂ)) X/
      ContinuedUP.fullW .axial ell hell σ (-(ν:ℂ))) (𝓝[>] 0)
      (𝓝 (-((staticInfinityMode .axial ell X/staticInfinityNormalization ell:ℝ):ℂ))) := by
  obtain ⟨C,hC,hline,hw⟩ := low_frequency_amplitude_actual_origin_projective_data ell hell hσ
  have hn : -C*(staticInfinityNormalization ell:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hC)
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  have hu := (low_frequency_amplitude_actual_origin_state_limit ell hell hσ X).fst_nhds
  rw [hline X] at hu
  have hq := hu.div hw hn
  have he : (C*(staticInfinityMode .axial ell X:ℂ))/(-C*(staticInfinityNormalization ell:ℂ)) =
      -((staticInfinityMode .axial ell X/staticInfinityNormalization ell:ℝ):ℂ) := by
    push_cast
    field_simp [hC,Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne']
    ring
  change Tendsto (fun ν : ℝ => ((-(ν:ℂ))^ell*ContinuedUP.value .axial ell σ (-(ν:ℂ)) X)/
    ((-(ν:ℂ))^ell*ContinuedUP.fullW .axial ell hell σ (-(ν:ℂ)))) _
      (𝓝 ((C*(staticInfinityMode .axial ell X:ℂ))/(-C*(staticInfinityNormalization ell:ℂ)))) at hq
  rw [he] at hq
  apply hq.congr'
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_actual_origin_fullW_nonzero ell hell hσ] with ν hν hW
  have hs : (-(ν:ℂ))^ell ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
  field_simp [hs,hW]
  ring

end RWZ
