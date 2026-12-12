import RWZ.LowFrequencyBranchFirstUniformBound
import RWZ.LowFrequencyAmplitudeBankZeroSeedResponse

namespace RWZ.LowFrequencyBranchFirst.Response
open Set Filter
open scoped Topology

noncomputable def clampedSeed (ell : ℕ) (ν A σ u : ℝ) : ℂ :=
  lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ
    (lowFrequencyAmplitudeActualNIALogPhase ν σ) (max u 0)

noncomputable def limitSeed (ell : ℕ) (C : ℂ) (A σ u : ℝ) : ℂ :=
  Matched.spatialSeed ell C (exteriorRayPoint A 0 σ (max u 0))

theorem actual_clamped_seed_dictionary (ell : ℕ) (ν A σ u : ℝ) :
    clampedSeed ell ν A σ u=Uniform.renormalizedForcing ell ν A σ (max u 0) := by
  unfold clampedSeed Uniform.renormalizedForcing
  rw [low_frequency_amplitude_actual_seed_forcing_dictionary ell ν A σ (le_max_right u 0)]
  dsimp [lowFrequencyAmplitudeActualNIAResponseSeed,lowFrequencyAmplitudeActualNIALogPhase]
  push_cast
  ring

theorem actual_clamped_seed_continuous (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,Continuous (clampedSeed ell ν A σ) := by
  obtain ⟨D,_hD,hcontrol⟩ := low_frequency_amplitude_actual_NIA_response_seed_control ell hell hA hσ
  filter_upwards [hcontrol] with ν hν
  exact (hν (lowFrequencyAmplitudeActualNIALogPhase ν σ)).1.comp (continuous_id.max continuous_const)

theorem actual_clamped_seed_log_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ u : ℝ,
      ‖clampedSeed ell ν A σ u‖≤D*lowFrequencyAmplitudeResolventLogWeight u := by
  obtain ⟨D,hD,hb⟩ := Uniform.actual_clamped_forcing_log_bound ell hell hA hσ
  refine ⟨D,hD,hb.mono (fun ν hν u => ?_)⟩
  rw [actual_clamped_seed_dictionary]
  exact hν u

theorem actual_limit_seed_continuous (ell : ℕ) (hell : 2≤ell) (C : ℂ)
    {A σ : ℝ} (hA : 0<A) : Continuous (limitSeed ell C A σ) := by
  have hc : Continuous (fun u : ℝ => exteriorRayPoint A 0 σ (max u 0)) := by
    dsimp [exteriorRayPoint]
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro u
  have hZ : 0<(exteriorRayPoint A 0 σ (max u 0)).re := by
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA
  exact (SeedBasis.actual_diagonal_seed_analytic ell hell C _ hZ).continuousAt.comp
    (f:=fun v : ℝ => exteriorRayPoint A 0 σ (max v 0)) hc.continuousAt

/-- SAME literal actual response seed, with its true raw clamp, has
the derived common spatial pointwise limit. No desired seed is chosen. -/
theorem actual_clamped_seed_pointwise (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ u : ℝ,
      Tendsto (fun ν : ℝ => clampedSeed ell ν A σ u) (𝓝[>] 0)
        (𝓝 (limitSeed ell C A σ u)) := by
  obtain ⟨C,hlimit,_hresponse⟩ := low_frequency_amplitude_actual_response_seed_common_zero_response ell hell
  exact ⟨C,fun A hA σ hσ u => hlimit A hA σ hσ (max u 0) (le_max_right _ _)⟩

end RWZ.LowFrequencyBranchFirst.Response
