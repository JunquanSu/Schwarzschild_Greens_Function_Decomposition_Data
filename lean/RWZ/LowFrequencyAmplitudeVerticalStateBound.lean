import RWZ.LowFrequencyAmplitudeVertical

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- The reference also has a common bound on the whole actual vertical
ray. Its fixed-anchor frequency continuity and the derived reference ratio
bound supply this estimate, not any assumed UP amplitude. -/
theorem low_frequency_amplitude_actual_vertical_M_uniform_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, 0 ≤ t → ‖lowFrequencyAmplitudeVerticalM ell ν A σ t‖ ≤ D := by
  obtain ⟨C,hC,hRatio⟩ := low_frequency_amplitude_actual_vertical_reference_ratio ell A hA
  let B := ‖lowFrequencyAmplitudeVerticalM ell 0 A σ 0‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hanchor : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ‖lowFrequencyAmplitudeVerticalM ell ν A σ 0‖ ≤ B := by
    have h := ((low_frequency_amplitude_vertical_M_frequency_continuous ell A σ 0).tendsto 0).norm
    exact (h.eventually (eventually_le_nhds (by dsimp [B]; linarith))).filter_mono nhdsWithin_le_nhds
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [hRatio,hanchor,low_frequency_amplitude_actual_vertical_system ell hell hA hσ]
    with ν hr ha hs t ht
  have hn := (hs 0).1
  have hb := mul_le_mul (hr σ hσ 0 t le_rfl ht) ha (norm_nonneg _) hC.le
  rwa [←norm_mul,div_mul_cancel₀ _ hn] at hb

theorem low_frequency_amplitude_actual_vertical_density_majorant (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, 0 ≤ t → ‖lowFrequencyAmplitudeVerticalDensity ell ν A σ t‖ ≤ D/(1+t)^2 := by
  obtain ⟨CR,hCR,hr⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  obtain ⟨CM,hCM,hm⟩ := low_frequency_amplitude_actual_vertical_M_uniform_bound ell hell hA hσ
  obtain ⟨CE,hCE,he⟩ := low_frequency_amplitude_actual_vertical_uniform_bound ell hell hA hσ
  refine ⟨CR*CM^2*CE,by positivity,?_⟩
  filter_upwards [hr,hm,he] with ν hR hM hE t ht
  have hp : 0 < 1+t := by linarith
  rw [lowFrequencyAmplitudeVerticalDensity,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (CR/(1+t)^3)*CM^2*CE :=
      mul_le_mul (mul_le_mul (hR t ht) (pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
        (by positivity) (by positivity)) (hE t ht) (norm_nonneg _) (by positivity)
    _ = (CR*CM^2*CE)/(1+t)^3 := by ring
    _ ≤ (CR*CM^2*CE)/(1+t)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hp 2)
      nlinarith [sq_nonneg (1+t)]

end RWZ
