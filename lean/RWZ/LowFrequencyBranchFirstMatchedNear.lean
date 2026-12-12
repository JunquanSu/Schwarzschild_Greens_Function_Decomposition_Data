import RWZ.LowFrequencyBranchFirstMatchedFar
import RWZ.LowFrequencyBranchFirstNearIntegral

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def nearFirst (ell : ℕ) (A σ t R : ℝ) : ℂ :=
  ∫ u in t..R^2,deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ u

noncomputable def nearDifference (ell : ℕ) (A σ t R : ℝ) : ℂ :=
  ∫ u in t..R^2,Forcing.zeroProfileDensity ell (frequency R) A σ t u-
    Forcing.zeroProfileDensity ell 0 A σ t u

/-- The actual finite difference is its actual first derivative plus
the already proved integrated complex Taylor remainder. -/
theorem actual_near_first_difference_identity (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ R : ℝ in atTop,
      nearDifference ell A σ t R-laplace R*nearFirst ell A σ t R=
        ∫ u in t..R^2,Near.error ell (frequency R) A σ t u := by
  have hν := Far.cubic_frequency_tendsto
  filter_upwards [hν.eventually (Near.actual_near_error_interval_integrable ell hell hA hσ),
    (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R herr hT
  have hD : IntervalIntegrable (fun u : ℝ =>
      deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) volume t (R^2) :=
    ((Near.actual_weighted_first_continuousOn ell hell hA hσ t).mono
    (show Icc t (R^2) ⊆ Ici t from fun _ h => h.1)).intervalIntegrable_of_Icc hT
  have he : IntervalIntegrable (Near.error ell (frequency R) A σ t) volume t (R^2) :=
    herr t (R^2) hT
  have hdensity : (fun u : ℝ => Forcing.zeroProfileDensity ell (frequency R) A σ t u-
      Forcing.zeroProfileDensity ell 0 A σ t u)=
      (fun u => Near.error ell (frequency R) A σ t u+
        laplace R*(deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
          lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)) := by
    funext u
    dsimp [Forcing.zeroProfileDensity,Near.error,laplace]
    ring
  unfold nearDifference nearFirst
  rw [hdensity,intervalIntegral.integral_add he (hD.const_mul _),
    intervalIntegral.integral_const_mul]
  ring

theorem actual_near_first_difference_error (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    Tendsto (fun R : ℝ => nearDifference ell A σ t R/laplace R-
      nearFirst ell A σ t R) atTop (𝓝 0) := by
  have h := matched_division_limit (Near.actual_matched_near_error_tendsto ell hell hA hσ ht)
  apply h.congr'
  filter_upwards [actual_near_first_difference_identity ell hell hA hσ,
    eventually_ge_atTop (1:ℝ)] with R hi hR
  change (∫ u in t..R^2,Near.error ell (frequency R) A σ t u)/laplace R=_
  rw [←hi]
  have hs : laplace R≠0 := by
    dsimp [laplace,frequency]
    exact neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero _ (by linarith))))
  field_simp [hs]

end RWZ.LowFrequencyBranchFirst.Matched
