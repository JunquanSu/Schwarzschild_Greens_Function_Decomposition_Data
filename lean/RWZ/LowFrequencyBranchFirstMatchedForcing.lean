import RWZ.LowFrequencyBranchFirstMatchedTail

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter
open scoped Topology

noncomputable def spatialSeed (ell : ℕ) (C Z : ℂ) : ℂ :=
  C+SpatialForcing.firstForcingInfinity ell (exteriorAnalyticRho Z)-
    (SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho Z) Z+
      Complex.log (exteriorAnalyticRho Z))

/-- Actual whole-operator first difference at the moving matching scale.
The finite actual Taylor estimate, zero-profile far model, exact zero
double pole, and both spatial finite parts are all consumed here.
No shared-first-jet or physical branch-strength premise is assumed. -/
theorem actual_matched_forcing_first_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      ∀ t : ℝ,0≤t →
      Tendsto (fun R : ℝ => actualForcing ell (frequency R) A σ t/laplace R+
        logFactor σ R) atTop (𝓝 (spatialSeed ell C (exteriorRayPoint A 0 σ t))) := by
  obtain ⟨K,hfar⟩ := actual_far_first_difference_limit ell hell
  refine ⟨FreePath.closedInfinity ell-K,fun A hA σ hσ t ht => ?_⟩
  have hnear := actual_near_first_difference_error ell hell hA hσ ht
  have hfirst := (SpatialForcing.actual_first_forcing_finite_part_limit ell hell hA hσ ht).comp
    (tendsto_pow_atTop (by norm_num : 2≠0))
  have h := (hnear.add hfirst).add (hfar A hA σ hσ t ht)
  simp only [zero_add] at h
  have hlim :
      (SpatialForcing.firstForcingInfinity ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))-
        (SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
          (exteriorRayPoint A 0 σ t)+Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))))+
        (FreePath.closedInfinity ell-K)=spatialSeed ell (FreePath.closedInfinity ell-K)
          (exteriorRayPoint A 0 σ t) := by dsimp [spatialSeed];ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [actual_forcing_matching_split ell hell hA hσ ht] with R hs
  change (nearDifference ell A σ t R/laplace R-nearFirst ell A σ t R+
    (nearFirst ell A σ t R-Complex.log (radius A σ R)))+
      ((nonzeroFar ell A σ t R-zeroFar ell A σ t R)/laplace R+
        logFactor σ R+Complex.log (radius A σ R))=_
  rw [hs]
  ring

end RWZ.LowFrequencyBranchFirst.Matched
