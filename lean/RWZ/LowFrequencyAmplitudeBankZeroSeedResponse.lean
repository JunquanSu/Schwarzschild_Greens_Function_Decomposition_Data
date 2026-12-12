import RWZ.LowFrequencyAmplitudeBankZeroContour
import RWZ.LowFrequencyBranchFirstSeedGrowth
import RWZ.LowFrequencyAmplitudeBankResponse

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Exact dictionary to the SAME forcing in the frozen inverse/response
packets. This is not an identification of separately chosen solutions. -/
theorem low_frequency_amplitude_actual_seed_forcing_dictionary (ell : ℕ)
    (ν A σ : ℝ) {t : ℝ} (ht : 0≤t) :
    LowFrequencyBranchFirst.Matched.actualForcing ell ν A σ t=
      lowFrequencyAmplitudeActualNIAForcing ell ν A σ t := by
  simpa only [LowFrequencyBranchFirst.Matched.actualForcing,
    LowFrequencyBranchFirst.Forcing.zeroProfileDensity] using
      (low_frequency_amplitude_actual_NIA_forcing_dictionary ell ν A σ ht).symm

/-- Actual spatial forcing seed, with all holomorphy/outer-growth
data discharged from the immutable producer. The scalar C is arbitrary
here: equality is not an assumed bank matching or frequency-jet datum. -/
theorem low_frequency_amplitude_actual_seed_zero_response (ell : ℕ) (hell : 2≤ell)
    (C : ℂ) {A : ℝ} (hA : 0<A) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A 1 (fun u =>
      LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 1 (max u 0))) 0=
      lowFrequencyAmplitudeActualNIAInverse ell 0 A (-1) (fun u =>
        LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 (-1) (max u 0))) 0 := by
  have hg := LowFrequencyBranchFirst.SeedBasis.actual_diagonal_seed_analytic ell hell C
  obtain ⟨R,D,hR,hD,hbound⟩ := LowFrequencyBranchFirst.SeedBasis.actual_seed_uniform_log_growth ell hell C
  apply low_frequency_amplitude_actual_zero_contour_clamped_both_rays ell hell (δ:=A/2)
    (by positivity) (by linarith) hg
  refine ⟨R,D,hR,hD,fun Z hZ hn => ?_⟩
  exact hbound Z (lt_of_lt_of_le (by positivity : (0:ℝ)<A/2) hZ) hn

/-- SAME actual full-nu forcing-limit seed and SAME actual zero inverse
responses on BOTH physical banks. Caller premises are ONLY physical ell.
No desired seed regularity, limit, inverse equality or matching is an
input. NONZERO-frequency inverse convergence still requires the separate
uniform logarithmic seed bound; no shared UP first jet or qN is asserted. -/
theorem low_frequency_amplitude_actual_forcing_seed_common_zero_response (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,
      (∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ t : ℝ,0≤t →
        Tendsto (fun ν : ℝ => LowFrequencyBranchFirst.Matched.actualForcing ell ν A σ t/(-(ν:ℂ))+
          (Real.log ν:ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I) (𝓝[>] 0)
          (𝓝 (LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 σ t)))) ∧
      ∀ A : ℝ,0<A →
        lowFrequencyAmplitudeActualNIAInverse ell 0 A 1 (fun u =>
          LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 1 (max u 0))) 0=
          lowFrequencyAmplitudeActualNIAInverse ell 0 A (-1) (fun u =>
            LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 (-1) (max u 0))) 0 := by
  obtain ⟨C,_hg,_hb,hlimit⟩ := LowFrequencyBranchFirst.SeedBasis.actual_common_forcing_seed ell hell
  exact ⟨C,hlimit,fun A hA => low_frequency_amplitude_actual_seed_zero_response ell hell C hA⟩

/-- The literal seed in the frozen renormalized ACTUAL Jost response
has the proved common spatial limit, whose actual S0 anchor response is
the same on both banks. No uniform nonzero-frequency seed bound or
frequency inverse-convergence claim is hidden in this statement. -/
theorem low_frequency_amplitude_actual_response_seed_common_zero_response (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,
      (∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ t : ℝ,0≤t →
        Tendsto (fun ν : ℝ => lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ
          (lowFrequencyAmplitudeActualNIALogPhase ν σ) t) (𝓝[>] 0)
          (𝓝 (LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 σ t)))) ∧
      ∀ A : ℝ,0<A →
        lowFrequencyAmplitudeActualNIAInverse ell 0 A 1 (fun u =>
          LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 1 (max u 0))) 0=
          lowFrequencyAmplitudeActualNIAInverse ell 0 A (-1) (fun u =>
            LowFrequencyBranchFirst.Matched.spatialSeed ell C (exteriorRayPoint A 0 (-1) (max u 0))) 0 := by
  obtain ⟨C,hlimit,hresponse⟩ := low_frequency_amplitude_actual_forcing_seed_common_zero_response ell hell
  refine ⟨C,?_,hresponse⟩
  intro A hA σ hσ t ht
  apply (hlimit A hA σ hσ t ht).congr'
  exact Eventually.of_forall (fun ν => by
    dsimp only
    rw [low_frequency_amplitude_actual_seed_forcing_dictionary ell ν A σ ht]
    dsimp [lowFrequencyAmplitudeActualNIAResponseSeed,lowFrequencyAmplitudeActualNIALogPhase]
    push_cast
    ring)

end RWZ
