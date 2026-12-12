import RWZ.LowFrequencyBranchFirstMatchedErrors

namespace RWZ.LowFrequencyBranchFirst.Matched
open Filter
open scoped Topology

/-- Actual nonzero-frequency minus zero-frequency tails have the common
renormalized free finite part. Both tails use the SAME actual zero profile;
the two physical principal-log lifts are retained exactly. -/
theorem actual_far_first_difference_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ K : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      ∀ t : ℝ,0≤t →
      Tendsto (fun R : ℝ =>
        (nonzeroFar ell A σ t R-zeroFar ell A σ t R)/laplace R+
          logFactor σ R+Complex.log (radius A σ R)) atTop
        (𝓝 (FreePath.closedInfinity ell-K)) := by
  obtain ⟨K,hK⟩ := actual_free_renormalized_endpoint_limit ell hell
  refine ⟨K,fun A hA σ hσ t ht => ?_⟩
  have h := (hK A hA σ hσ).add
    ((actual_nonzero_far_endpoint_error ell hell hA hσ ht).sub
      (actual_zero_far_pole_error ell hell hA hσ ht))
  simp only [sub_zero,add_zero] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun R => by dsimp;ring)

end RWZ.LowFrequencyBranchFirst.Matched
