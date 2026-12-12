import RWZ.SpecialFrequencyRemovableEll
import RWZ.SpecialFrequencyRemovableGerm

/-!
Actual canonical RW lower-AS removable frequency germ at each finite real
observer. This consumes the constructed canonical propagation, its proved
meromorphy and the actual Miracle residue. The derivative defining the finite
value is NOT evaluated here or identified with a raw recurrence assignment,
analytic seed or CH coefficient.
-/

namespace RWZ
open Set Filter Metric
open scoped Topology

noncomputable def physicalRWLowerASGerm (L : ℝ) (N : ℕ) (X : ℝ) : ℂ → ℂ :=
  removableGerm (fun s => physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2)

theorem removable_actual_rw_meromorphic (L : ℝ) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    MeromorphicAt (fun s => physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2) :=
  canonical_horizon_meromorphic (physicalRWExpansion L) N hN X

theorem removable_actual_rw_regularized_analytic {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    AnalyticAt ℂ (fun s : ℂ => (s+(N:ℂ)/2)*physicalRWCanonicalHorizon L s X)
      (-(N:ℂ)/2) := by
  have hz : Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2))*physicalRWCanonicalHorizon L s X)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
    simpa only [neg_div, sub_neg_eq_add] using miracle_actual_rw_zero_laurent hL N hN hfreq X
  simpa only [neg_div, sub_neg_eq_add] using
    removable_regularized_analytic (removable_actual_rw_meromorphic L N hN X) hz

theorem removable_actual_rw_germ_analytic {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    AnalyticAt ℂ (physicalRWLowerASGerm L N X) (-(N:ℂ)/2) := by
  apply removable_germ_analytic (removable_actual_rw_meromorphic L N hN X)
  simpa only [neg_div, sub_neg_eq_add] using miracle_actual_rw_zero_laurent hL N hN hfreq X

theorem removable_actual_rw_germ_eq (L : ℝ) (N : ℕ) (X : ℝ) {s : ℂ}
    (hs : s ≠ -(N:ℂ)/2) :
    physicalRWLowerASGerm L N X s = physicalRWCanonicalHorizon L s X :=
  removable_germ_eq_off_point _ _ hs

theorem removable_actual_rw_germ_limit {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    Tendsto (fun s => physicalRWCanonicalHorizon L s X) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalRWLowerASGerm L N X (-(N:ℂ)/2))) := by
  apply removable_germ_limit (removable_actual_rw_meromorphic L N hN X)
  simpa only [neg_div, sub_neg_eq_add] using miracle_actual_rw_zero_laurent hL N hN hfreq X

/-- An exact construction of the finite part, not its physical evaluation. -/
theorem removable_actual_rw_finite_value (L : ℝ) (N : ℕ) (X : ℝ) :
    physicalRWLowerASGerm L N X (-(N:ℂ)/2) =
      deriv (fun s : ℂ => (s+(N:ℂ)/2)*physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2) := by
  simpa only [physicalRWLowerASGerm, neg_div, sub_neg_eq_add] using
    removable_germ_finite_value (fun s => physicalRWCanonicalHorizon L s X) (-(N:ℂ)/2)

/-- A genuine analytic neighborhood of the constructed finite extension;
agreement with the original family is proved at every punctured point. -/
theorem removable_actual_rw_extension {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ (physicalRWLowerASGerm L N X) (ball (-(N:ℂ)/2) r) ∧
      EqOn (physicalRWLowerASGerm L N X) (fun s => physicalRWCanonicalHorizon L s X)
        ({-(N:ℂ)/2}ᶜ) ∧
      Tendsto (fun s => physicalRWCanonicalHorizon L s X) (𝓝[≠] (-(N:ℂ)/2))
        (𝓝 (physicalRWLowerASGerm L N X (-(N:ℂ)/2))) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    (removable_actual_rw_germ_analytic hL N hN hfreq X).eventually_analyticAt
  exact ⟨r, hr, hb, fun _ hs => removable_actual_rw_germ_eq L N X hs,
    removable_actual_rw_germ_limit hL N hN hfreq X⟩

theorem removable_integer_ell_germ_analytic (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    AnalyticAt ℂ (physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X)
      (-(removableASIndex ell:ℂ)/2) :=
  removable_actual_rw_germ_analytic (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell) X

theorem removable_integer_ell_extension (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ (physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X)
        (ball (-(removableASIndex ell:ℂ)/2) r) ∧
      EqOn (physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X)
        (fun s => physicalRWCanonicalHorizon (multipoleL ell) s X)
        ({-(removableASIndex ell:ℂ)/2}ᶜ) ∧
      Tendsto (fun s => physicalRWCanonicalHorizon (multipoleL ell) s X)
        (𝓝[≠] (-(removableASIndex ell:ℂ)/2))
        (𝓝 (physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X
          (-(removableASIndex ell:ℂ)/2))) :=
  removable_actual_rw_extension (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell) X

theorem removable_integer_ell_germ_at_minus_gamma (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    AnalyticAt ℂ (physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X)
      (-(darbouxGamma (multipoleL ell):ℂ)) := by
  rw [← removable_integer_ell_lower_as_point ell]
  exact removable_integer_ell_germ_analytic ell hell X

end RWZ
