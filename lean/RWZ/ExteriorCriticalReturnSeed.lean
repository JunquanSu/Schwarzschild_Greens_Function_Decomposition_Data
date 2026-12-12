import RWZ.ExteriorCriticalReturnModes
import RWZ.ActualUPCriticalTransferTerminal

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def criticalState (ell : ℕ) (a R B : ℝ) (s : ℂ) (δ t : ℝ) : RadialState :=
  Complex.exp (s*(Complex.I*(Real.pi:ℂ))) • returnState ell a R B s δ t

theorem return_gap_identity {R : ℝ} (hR : 0 < R) : 1/sqrt R = sqrt R/R := by
  apply (eq_div_iff hR.ne').mpr
  simpa only [gap,mul_comm] using radius_gap_identity hR

theorem return_initial_time {R : ℝ} (hR : 0 < R) (B : ℝ) :
    returnTime B (1/sqrt R) 0 = transferTime R B (sqrt R) := by
  unfold returnTime transferTime
  rw [return_gap_identity hR]
  ring

/-- The initial state is exactly MAIN's selected actual terminal family,
with its original critical phase and BOTH derivative rows. -/
theorem return_initial_actual_terminal (ell : ℕ) (a B : ℝ) {R : ℝ}
    (hR : 0 < R) (s : ℂ) :
    criticalState ell a R B s (1/sqrt R) 0 = transferState ell a R B s (sqrt R) := by
  unfold criticalState returnState
  rw [return_initial_time hR]
  apply Prod.ext
  · rfl
  · simp only [Prod.smul_snd,smul_eq_mul,transferState]
    ring

/-- The terminal seed is a theorem about the actual family, not a new
matching premise in a generic return theorem. -/
theorem return_actual_seed (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ,
      ‖s+(R:ℂ)‖ ≤ a →
      ‖criticalState ell a R B s (1/sqrt R) 0-
        actualUPCriticalPlaneState (criticalCollarScaled s R (sqrt R))‖ ≤ C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_UP_critical_terminal ell hell ha hB
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs
  rw [return_initial_actual_terminal ell a B (hR0.trans_le hR)]
  exact (hb R hR).2 s hs

theorem return_critical_phase_bound {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖Complex.exp (s*(Complex.I*(Real.pi:ℂ)))‖ ≤ Real.exp (Real.pi*a) := by
  have him : |s.im| ≤ a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using
      (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hi : (s*(Complex.I*(Real.pi:ℂ))).re = -Real.pi*s.im := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [hi]
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp him).1 Real.pi_pos.le
  linarith

end RWZ.ExteriorCriticalReturn
