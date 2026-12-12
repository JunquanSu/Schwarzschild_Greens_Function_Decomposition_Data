import RWZ.GreenKernelClosedContinuationCanonical
import RWZ.StaticInfinityLeading

/-! F4: actual unscaled horizon state on a genuine complex zero disk.
No limiting/matching state is supplied as a hypothesis. -/
namespace RWZ
open Set Filter Metric
open scoped Topology

theorem low_frequency_actual_horizon_state (d : PhysicalHorizonExpansion)
    (s : ℂ) (X : ℝ) :
    canonicalHorizonState d s X =
      (canonicalHorizon d s X, deriv (canonicalHorizon d s) X) := by
  apply Prod.ext
  · rfl
  · exact (continued_horizon_derivative d.continuous d.w
      (horizonExpansionAnchor d) s X).deriv.symm

/-- This is the actual spatial derivative, without division by s. -/
theorem low_frequency_actual_horizon_rows_analytic (d : PhysicalHorizonExpansion)
    (X : ℝ) (s : ℂ) (hs : ‖s‖ < (1/4:ℝ)) :
    AnalyticAt ℂ (fun t => canonicalHorizon d t X) s ∧
    AnalyticAt ℂ (fun t => deriv (canonicalHorizon d t) X) s := by
  have hr : -(1/4:ℝ) < s.re := by
    have h := Complex.abs_re_le_norm s
    have hn := neg_abs_le s.re
    linarith
  have h := GreenKernel.ClosedContinuation.canonical_state_strip_analytic d X s hr
  constructor
  · exact GreenKernel.ClosedContinuation.canonical_strip_analytic d X s hr
  · have hj := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
      (canonicalHorizonState d s X)).comp (f := fun t => canonicalHorizonState d t X) h
    simpa only [low_frequency_actual_horizon_state] using hj

theorem low_frequency_actual_horizon_disk (d : PhysicalHorizonExpansion) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => (canonicalHorizon d s X, deriv (canonicalHorizon d s) X))
      (ball 0 (1/4:ℝ)) := by
  intro s hs
  rw [mem_ball_zero_iff] at hs
  have h := low_frequency_actual_horizon_rows_analytic d X s hs
  exact h.1.prod h.2

theorem low_frequency_actual_static_derivative (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    deriv (canonicalHorizon (staticInfinityExpansion p ell hell) 0) X =
      ((deriv (staticInfinityHorizon p ell) X : ℝ) : ℂ) := by
  have he : canonicalHorizon (staticInfinityExpansion p ell hell) 0 =
      fun y => (staticInfinityHorizon p ell y : ℂ) :=
    funext (static_infinity_actual_horizon p ell hell)
  rw [he]
  exact ((static_infinity_horizon_state p ell hell).1 X).hasDerivAt.ofReal_comp.deriv

/-- Full complex-neighborhood limit, including approaches from Re s<0.
The static value is the existing finite RW polynomial / polar rational field. -/
theorem low_frequency_actual_horizon_static_limit (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    Tendsto (fun s : ℂ => (canonicalHorizon (staticInfinityExpansion p ell hell) s X,
      deriv (canonicalHorizon (staticInfinityExpansion p ell hell) s) X)) (𝓝 0)
      (𝓝 ((staticInfinityHorizon p ell X : ℂ),
        ((deriv (staticInfinityHorizon p ell) X : ℝ) : ℂ))) := by
  have ha := low_frequency_actual_horizon_disk (staticInfinityExpansion p ell hell) X
    0 (mem_ball_self (by norm_num : (0:ℝ)<1/4))
  have ht := ha.continuousAt.tendsto
  simpa only [static_infinity_actual_horizon,
    low_frequency_actual_static_derivative] using ht

/-- A quantitative germ bound on both actual unscaled horizon rows. -/
theorem low_frequency_actual_horizon_error (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    (fun s : ℂ => (canonicalHorizon (staticInfinityExpansion p ell hell) s X,
        deriv (canonicalHorizon (staticInfinityExpansion p ell hell) s) X) -
      ((staticInfinityHorizon p ell X : ℂ),
        ((deriv (staticInfinityHorizon p ell) X : ℝ) : ℂ))) =O[𝓝 0] (fun s : ℂ => s) := by
  have h := (low_frequency_actual_horizon_disk (staticInfinityExpansion p ell hell) X
    0 (mem_ball_self (by norm_num : (0:ℝ)<1/4))).differentiableAt.isBigO_sub
  simpa only [static_infinity_actual_horizon,
    low_frequency_actual_static_derivative,sub_zero] using h

theorem low_frequency_actual_rw_static_limit (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    Tendsto (fun s : ℂ => (canonicalHorizon (physicalRWExpansion (multipoleL ell)) s X,
      deriv (canonicalHorizon (physicalRWExpansion (multipoleL ell)) s) X)) (𝓝 0)
      (𝓝 ((((staticRWHorizonPolynomial ell).eval (exteriorRho X) : ℝ) : ℂ),
        (((staticRWHorizonPolynomial ell).derivative.eval (exteriorRho X)*
          ((exteriorRho X-1)/exteriorRho X) : ℝ) : ℂ))) := by
  have h := low_frequency_actual_horizon_static_limit .axial ell hell X
  rw [static_infinity_rw_first_formula] at h
  exact h

theorem low_frequency_actual_polar_static_limit (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    Tendsto (fun s : ℂ =>
      (canonicalHorizon (staticInfinityExpansion .polar ell hell) s X,
        deriv (canonicalHorizon (staticInfinityExpansion .polar ell hell) s) X)) (𝓝 0)
      (𝓝 ((staticPolarRadius ell (exteriorRho X) : ℂ),
        ((((darbouxU (multipoleL ell) (exteriorZ X)^2-darbouxGamma (multipoleL ell)^2)*
          staticInfinityHorizon .axial ell X+
          darbouxU (multipoleL ell) (exteriorZ X)*
            deriv (staticInfinityHorizon .axial ell) X)/
          darbouxGamma (multipoleL ell) : ℝ) : ℂ))) := by
  have h := low_frequency_actual_horizon_static_limit .polar ell hell X
  rw [static_infinity_polar_first_formula ell hell X] at h
  exact h

end RWZ
