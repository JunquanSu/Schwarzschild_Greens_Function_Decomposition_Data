import RWZ.RetardedInverseTime
import RWZ.RetardedInverseWeakControls

/-! The actual causal and weak-source constructions are the SAME function.
No wave-front point limit is used. The radial +delta convention gives
the time operator source -delta(T)delta(X-Y). -/
namespace RWZ.RetardedInversePhysicalBridge
open Set Filter MeasureTheory GreenKernel
open scoped Topology ContDiff

theorem same_time_kernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y T : ℝ) :
    RetardedInverseTime.timeKernel p ell hell X Y T=
      RetardedInverseWeak.weakTimeKernel p ell hell c hc X Y T := by
  rw [RetardedInverseTime.timeKernel_line p ell hell c hc X Y T,
    RetardedInverseWeak.weakTimeKernel,RetardedInverseWeak.freeTime]

theorem remainder_reciprocity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y T : ℝ) :
    RetardedInverse.remainderIFT p ell hell c hc X Y T=
      RetardedInverse.remainderIFT p ell hell c hc Y X T := by
  unfold RetardedInverse.remainderIFT
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold RetardedInverse.modulatedRemainder RetardedInverse.lineRemainder RetardedInverse.lineKernel
  rw [upper_physical_kernel_reciprocity p ell hell]
  simp only [freeKernel,abs_sub_comm]

theorem time_reciprocity (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y T : ℝ) :
    RetardedInverseTime.timeKernel p ell hell X Y T=
      RetardedInverseTime.timeKernel p ell hell Y X T := by
  unfold RetardedInverseTime.timeKernel RetardedInverseTime.remainderTime
  rw [remainder_reciprocity,abs_sub_comm]

/-- Actual retarded fundamental solution in the stated weak sense:
strict causal support, spacetime local integrability against every compact
smooth wave test, and the exact negative point source. All conclusions
refer to the SAME physical free-plus-remainder function. -/
theorem actual_retarded_weak_green (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (Y : ℝ) (φ : ℝ×ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∀ X T : ℝ,T < |X-Y| → RetardedInverseTime.timeKernel p ell hell X Y T=0) ∧
    Integrable (fun P : ℝ×ℝ => RetardedInverseTime.timeKernel p ell hell P.2 Y P.1 *
      RetardedInverseWeak.waveTest (fun X => (physicalPotential p ell X:ℂ)) φ P) ∧
    (∫ P : ℝ×ℝ, RetardedInverseTime.timeKernel p ell hell P.2 Y P.1 *
      RetardedInverseWeak.waveTest (fun X => (physicalPotential p ell X:ℂ)) φ P) = -φ (0,Y) := by
  refine ⟨fun X T hT => RetardedInverseTime.actual_time_before_front p ell hell X Y T hT,?_⟩
  simpa only [same_time_kernel p ell hell 1 (by norm_num)] using
    RetardedInverseWeak.actual_time_weak_source p ell hell 1 (by norm_num) Y hφ hφc

theorem actual_retarded_weak_green_derivatives (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (Y : ℝ) (φ : ℝ×ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun P : ℝ×ℝ => RetardedInverseTime.timeKernel p ell hell P.2 Y P.1 *
      (deriv (deriv (fun t : ℝ => φ (t,P.2))) P.1 -
        deriv (deriv (fun x : ℝ => φ (P.1,x))) P.2 +
          (physicalPotential p ell P.2:ℂ)*φ P)) ∧
    (∫ P : ℝ×ℝ, RetardedInverseTime.timeKernel p ell hell P.2 Y P.1 *
      (deriv (deriv (fun t : ℝ => φ (t,P.2))) P.1 -
        deriv (deriv (fun x : ℝ => φ (P.1,x))) P.2 +
          (physicalPotential p ell P.2:ℂ)*φ P)) = -φ (0,Y) := by
  simpa only [same_time_kernel p ell hell 1 (by norm_num)] using
    RetardedInverseWeak.actual_time_weak_source_derivatives p ell hell 1 (by norm_num) Y φ hφ hφc

end RWZ.RetardedInversePhysicalBridge
