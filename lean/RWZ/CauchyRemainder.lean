import Mathlib.Analysis.Complex.Liouville
import RWZ.Convergence
import Mathlib.Tactic.FunProp

namespace RWZ
open Real Metric Filter
open scoped Topology

/-- Full doubled-disk control gives a derivative estimate everywhere on the
inner disk. The whole complex bound is essential; a real-line error is not used. -/
theorem doubled_disk_derivative_bound {f : ℂ → ℂ} {c z : ℂ} {r E : ℝ}
    (hr : 0 < r) (hz : z ∈ closedBall c r)
    (hf : DiffContOnCl ℂ f (ball c (2*r)))
    (hbound : ∀ w ∈ closedBall c (2*r), ‖f w‖ ≤ E) : ‖deriv f z‖ ≤ E/r := by
  have hball : ball z r ⊆ ball c (2*r) := by
    intro w hw
    have hdist := dist_triangle w z c
    have hw' := mem_ball.mp hw
    have hz' := mem_closedBall.mp hz
    exact mem_ball.mpr (by linarith)
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.mono hball)
  intro w hw
  apply hbound w
  have hdist := dist_triangle w z c
  have hw' := mem_sphere.mp hw
  have hz' := mem_closedBall.mp hz
  exact mem_closedBall.mpr (by linarith)

/-- An exact negative-control family: uniformly small on the real axis, but
its derivative at zero is large. It is not an RWZ counterexample. -/
theorem real_error_derivative_counterexample (N : ℝ) (hN : 0 < N) :
    (∀ x : ℝ, |sin (N^2*x)/N| ≤ 1/N) ∧
    HasDerivAt (fun x : ℝ => sin (N^2*x)/N) N 0 := by
  constructor
  · intro x
    rw [abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) hN.le
  · have h := ((hasDerivAt_sin (N^2*0)).comp 0 ((hasDerivAt_id 0).const_mul (N^2))).div_const N
    convert h using 1 <;> simp [hN.ne',pow_two]
end RWZ
