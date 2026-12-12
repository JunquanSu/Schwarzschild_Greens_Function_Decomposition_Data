import RWZ.RightReflectedArcCoefficients

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

theorem right_reflected_arc_first_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : 0 < X) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (fun s => RightJost.first p ell σ s X) (closedRayDamping σ) := by
  apply (outgoing_closed_parameter_continuous p ell hell hX hσ 0).2.congr
  intro s hs
  have he := (spatial_jost_derivative_ray p ell hell hX hσ hs.2 hs.1 0).deriv
  simpa only [RightJost.first,exteriorRayPoint,Complex.ofReal_zero,mul_zero,zero_mul,add_zero] using he

theorem right_reflected_arc_horizon_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (S : Set ℝ) (f : ℝ → ℂ) (hf : ContinuousOn f S) (hre : ∀ t ∈ S, 0 ≤ (f t).re) :
    ContinuousOn (fun t => RightJost.horizonValue p ell hell (f t) X) S ∧
    ContinuousOn (fun t => deriv (RightJost.horizonValue p ell hell (f t)) X) S := by
  have hstate : ContinuousOn (fun t => canonicalHorizonState (horizonArcExpansion p ell hell) (f t) X) S := by
    intro t ht
    exact ((GreenKernel.ClosedContinuation.canonical_state_strip_analytic
      (horizonArcExpansion p ell hell) X (f t) (by linarith [hre t ht])).continuousAt).comp_continuousWithinAt (hf t ht)
  constructor
  · exact hstate.fst
  · have he : (fun t => deriv (RightJost.horizonValue p ell hell (f t)) X) =
        fun t => (canonicalHorizonState (horizonArcExpansion p ell hell) (f t) X).2 := by
      funext t
      exact (continued_horizon_derivative (horizonArcExpansion p ell hell).continuous
        (horizonArcExpansion p ell hell).w _ (f t) X).deriv
    rw [he]
    exact hstate.snd

/-- Actual coefficient continuity along any closed-bank upper path. -/
theorem right_reflected_arc_coefficients_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (S : Set ℝ) (f : ℝ → ℂ) (hf : ContinuousOn f S)
    (hre : ∀ t ∈ S, 0 ≤ (f t).re) (hs0 : ∀ t ∈ S, f t ≠ 0)
    (hd : ∀ t ∈ S, 0 ≤ (damping (f t) σ).re) :
    ContinuousOn (fun t => RightJost.connectionA p ell hell σ (f t)) S ∧
    ContinuousOn (fun t => RightJost.connectionB p ell hell σ (f t)) S := by
  have hh := right_reflected_arc_horizon_continuous p ell hell 1 S f hf hre
  have hu := (right_direct_arc_value_continuous p ell hell 1 (by norm_num) hσ).comp hf
    (fun t ht => ⟨hd t ht,hs0 t ht⟩)
  have hup := (right_reflected_arc_first_continuous p ell hell 1 (by norm_num) hσ).comp hf
    (fun t ht => ⟨hd t ht,hs0 t ht⟩)
  have hdm (t : ℝ) (ht : t ∈ S) : 0 ≤ (damping (-(f t)) (-σ)).re := by
    rw [RightJost.opposite_damping]
    exact hd t ht
  have hD := (right_direct_arc_value_continuous p ell hell 1 (by norm_num) (RightJost.opposite_direction hσ)).comp hf.neg
    (fun t ht => ⟨hdm t ht,neg_ne_zero.mpr (hs0 t ht)⟩)
  have hDp := (right_reflected_arc_first_continuous p ell hell 1 (by norm_num) (RightJost.opposite_direction hσ)).comp hf.neg
    (fun t ht => ⟨hdm t ht,neg_ne_zero.mpr (hs0 t ht)⟩)
  have hden : ∀ t ∈ S, (-2:ℂ)*f t ≠ 0 := fun t ht => mul_ne_zero (by norm_num) (hs0 t ht)
  constructor
  · exact ((hh.1.mul hup).sub (hu.mul hh.2)).div (continuousOn_const.mul hf) hden
  · exact ((hD.mul hh.2).sub (hh.1.mul hDp)).div (continuousOn_const.mul hf) hden

end RWZ
