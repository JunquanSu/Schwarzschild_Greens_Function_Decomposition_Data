import RWZ.LowFrequencyAmplitudeVerticalFlux
import RWZ.LowFrequencyAmplitudeVerticalInputs

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_vertical_comp_derivative {f : ℂ → ℂ} {df : ℂ}
    (A σ t : ℝ) (hf : HasDerivAt f df (exteriorRayPoint A 0 σ t)) :
    HasDerivAt (fun u : ℝ => f (exteriorRayPoint A 0 σ u)) (speed σ*df) t := by
  have he (u : ℝ) : (A:ℂ)+speed σ*(u:ℂ)=exteriorRayPoint A 0 σ u := by
    apply Complex.ext <;> simp [exteriorRayPoint,speed,Complex.mul_re,Complex.mul_im]
  have hp : HasDerivAt (fun z : ℂ => (A:ℂ)+speed σ*z) (speed σ) (t:ℂ) := by
    simpa only [mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul (speed σ)).const_add (A:ℂ)
  rw [←he t] at hf
  have h := (hf.comp (t:ℂ) hp).comp_ofReal
  convert h using 1
  · funext u
    dsimp only [Function.comp_apply]
    rw [he u]
  · ring

noncomputable def lowFrequencyAmplitudeVerticalE (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeSheetActualRatio ell σ (-(ν:ℂ)) (exteriorRayPoint A 0 σ t)

noncomputable def lowFrequencyAmplitudeVerticalG (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  speed σ*lowFrequencyAmplitudeSheetActualFlux ell σ (-(ν:ℂ)) (exteriorRayPoint A 0 σ t)

noncomputable def lowFrequencyAmplitudeVerticalM (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ t)

/-- The effective parameter residual retains BOTH tangent factors. For
sigma=±1 this is minus the actual spatial residual. -/
noncomputable def lowFrequencyAmplitudeVerticalR (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ t)

theorem low_frequency_amplitude_vertical_R_sign (ell : ℕ) (ν A t : ℝ) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) :
    lowFrequencyAmplitudeVerticalR ell ν A σ t =
      -lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ t) := by
  rcases hσ with rfl|rfl <;> simp [lowFrequencyAmplitudeVerticalR,speed,mul_pow]

/-- Actual first-order comparison system in real ray parameter. Its
effective residual has the exact v² sign; no real-axis sign is copied. -/
theorem low_frequency_amplitude_actual_vertical_system (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ,
      lowFrequencyAmplitudeVerticalM ell ν A σ t ≠ 0 ∧
      HasDerivAt (lowFrequencyAmplitudeVerticalE ell ν A σ)
        (lowFrequencyAmplitudeVerticalG ell ν A σ t/(lowFrequencyAmplitudeVerticalM ell ν A σ t)^2) t ∧
      HasDerivAt (lowFrequencyAmplitudeVerticalG ell ν A σ)
        (-lowFrequencyAmplitudeVerticalR ell ν A σ t*(lowFrequencyAmplitudeVerticalM ell ν A σ t)^2*
          lowFrequencyAmplitudeVerticalE ell ν A σ t) t := by
  filter_upwards [low_frequency_amplitude_actual_nia_frame ell hell hσ hA] with ν hν t
  have hp := hν (exteriorRayPoint A 0 σ t) (by simp [exterior_ray_re])
  refine ⟨hp.1,?_,?_⟩
  · have h := low_frequency_amplitude_vertical_comp_derivative A σ t hp.2.1
    convert h using 1
    dsimp [lowFrequencyAmplitudeVerticalG,lowFrequencyAmplitudeVerticalM]
    ring
  · have h := (low_frequency_amplitude_vertical_comp_derivative A σ t hp.2.2).const_mul (speed σ)
    convert h using 1
    dsimp [lowFrequencyAmplitudeVerticalR,lowFrequencyAmplitudeVerticalM,lowFrequencyAmplitudeVerticalE]
    ring

theorem low_frequency_amplitude_actual_vertical_E_unit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (lowFrequencyAmplitudeVerticalE ell ν A σ) atTop (𝓝 1) :=
  low_frequency_amplitude_actual_lateral_ratio_unit ell hell hA hσ
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
    (by simp [damping,speed,Complex.mul_re])

theorem low_frequency_amplitude_actual_vertical_G_zero (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (lowFrequencyAmplitudeVerticalG ell ν A σ) atTop (𝓝 0) := by
  simpa only [lowFrequencyAmplitudeVerticalG,mul_zero] using
    (low_frequency_amplitude_actual_nia_flux_endpoint ell hell hA hσ hν).const_mul (speed σ)

end RWZ
