import RWZ.ComplexHorizonClassical
import RWZ.ComplexHorizonStateAnalytic

namespace RWZ
open MeasureTheory Filter
open scoped Topology

theorem complex_horizon_zero_term (z : ℂ) (X : ℝ) (n : ℕ) :
    complexHorizonTerm (fun _ => 0) z n X = if n = 0 then 1 else 0 := by
  cases n <;> simp [complexHorizonTerm]

theorem complex_horizon_zero_envelope (z : ℂ) (X : ℝ) :
    complexHorizonEnvelope (fun _ => 0) z X = 1 := by
  simp [complexHorizonEnvelope,complex_horizon_zero_term]

theorem complex_horizon_zero_jost (z : ℂ) (X : ℝ) :
    complexHorizonIN (fun _ => 0) z X = Complex.exp (z*(X:ℂ)) := by
  simp [complexHorizonIN,complex_horizon_zero_envelope]

theorem complex_horizon_zero_state (z : ℂ) (X : ℝ) :
    complexHorizonINprime (fun _ => 0) z X = z*Complex.exp (z*(X:ℂ)) := by
  simp [complexHorizonINprime,complexHorizonFlux,complexHorizonDensity,complex_horizon_zero_envelope,mul_comm]

/-- Adversarial physical-damping instance: Re z=1>0, but the complex
numerator exceeds one. This rejects the tempting real-kernel bound. -/
theorem complex_horizon_numerator_one_false :
    ∃ z : ℂ, 0 < z.re ∧ 1 < ‖1-Complex.exp (-2*z*(1/2:ℝ))‖ := by
  let z : ℂ := 1+(Real.pi:ℂ)*Complex.I
  have he : Complex.exp (-2*z*(1/2:ℝ)) = -(Real.exp (-1):ℂ) := by
    have ha : -2*z*(1/2:ℝ) = (-1:ℂ)+(-(Real.pi:ℂ)*Complex.I) := by dsimp [z]; norm_num; ring
    rw [ha,Complex.exp_add]
    have hi : Complex.exp (-(Real.pi:ℂ)*Complex.I) = -1 := by
      rw [neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
      norm_num
    rw [hi]
    have hr : Complex.exp (-1) = (Real.exp (-1):ℂ) := by rw [Complex.ofReal_exp]; norm_num
    rw [hr]
    ring
  refine ⟨z,?_,?_⟩
  · norm_num [z,Complex.mul_re]
  · rw [he]
    have hc : (1:ℂ)- -(Real.exp (-1):ℂ) = ((1+Real.exp (-1):ℝ):ℂ) := by push_cast; ring
    rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [Real.exp_pos (-1)]

theorem complex_horizon_real_kernel {s : ℝ} (hs : 0 < s) (X u : ℝ) :
    complexHorizonKernel (s:ℂ) X u = (horizonKernel (2*s) X u:ℂ) := by
  rcases le_total u X with hu|hu
  · rw [complex_horizon_kernel_left (s:ℂ) hu,horizon_kernel_left (by linarith : 0 < 2*s) hu]
    push_cast
    congr 2 <;> ring
  · rw [complex_horizon_kernel_right (s:ℂ) hu,horizon_kernel_right (by linarith : 0 < 2*s) hu]
    simp
end RWZ
