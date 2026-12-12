import RWZ.LowFrequencyAmplitudeBankZeroResponseTail

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- The spatial Green density is built from the actual two static
solutions. It uses neither a zero-free static-UP premise nor division by
the actual static-UP or horizon solution. -/
noncomputable def lowFrequencyAmplitudeZeroResponseDensity (ell : ℕ) (A σ t : ℝ)
    (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ u)*
    lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)*
      lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)*g u

theorem low_frequency_amplitude_zero_response_density_dictionary (ell : ℕ) (A σ : ℝ)
    (g : ℝ → ℂ) {t u : ℝ} (htu : t≤u) :
    lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u=
      (speed σ/lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t))*
        lowFrequencyAmplitudeZeroResponseDensity ell A σ t g u := by
  rw [lowFrequencyAmplitudeZeroResponseKernel,max_eq_right htu]
  unfold lowFrequencyAmplitudeZeroResponseDensity
  ring

/-- Literal physical static Green formula for the SAME frozen
constructed S0. The sole path factor is i*sigma from dZ. All ordinary
unbounded-tail integrability and the nonzero comparison denominator are
derived from the actual fields; no desired response formula is assumed. -/
theorem low_frequency_amplitude_actual_zero_response_spatial (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1)
    {g : ℝ → ℂ} {B : ℝ} (hB : 0≤B) (hg : Continuous g)
    (hb : ∀ u,‖g u‖≤B*lowFrequencyAmplitudeResolventLogWeight u)
    {t : ℝ} (ht : 0≤t) :
    IntegrableOn (lowFrequencyAmplitudeZeroResponseDensity ell A σ t g) (Ioi t) ∧
      lowFrequencyAmplitudeActualNIAInverse ell 0 A σ g t=g t-
        (speed σ/lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t))*
          ∫ u in Ioi t,lowFrequencyAmplitudeZeroResponseDensity ell A σ t g u := by
  have hi := low_frequency_amplitude_actual_zero_response_tail ell hell hA hσ hB hg hb ht
  let c := speed σ/lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)
  have hc : c≠0 := by
    apply div_ne_zero
    · rcases hσ with rfl|rfl <;> simp [speed]
    · exact low_frequency_amplitude_zero_response_M_ne_zero ell (by simpa [exterior_ray_re] using hA)
  have he (u : ℝ) (hu : t<u) : lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u=
      c*lowFrequencyAmplitudeZeroResponseDensity ell A σ t g u :=
    low_frequency_amplitude_zero_response_density_dictionary ell A σ g hu.le
  have hd : IntegrableOn (lowFrequencyAmplitudeZeroResponseDensity ell A σ t g) (Ioi t) := by
    apply (hi.1.const_mul c⁻¹).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [he u hu,←mul_assoc,inv_mul_cancel₀ hc,one_mul]
  refine ⟨hd,?_⟩
  rw [hi.2]
  congr 1
  calc
    _ = ∫ u in Ioi t,c*lowFrequencyAmplitudeZeroResponseDensity ell A σ t g u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun u hu => he u hu
    _ = _ := integral_const_mul _ _

end RWZ
