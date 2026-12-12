import RWZ.ExteriorMatchingEndpointAnalytic
import RWZ.ExteriorMatchingEndpointCAS

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex

/-- Stable whole-disk actual RW outer endpoint packet. Physical
connection/incidence consumers need no desired endpoint-error premise.
The bank statement refers to the independently constructed vertical UP
continuation; the rest of the disk is its SAME tilted continuation. -/
theorem actual_rw_endpoint_disk (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R →
      AnalyticOnNhd ℂ (endpointFamily ell a R B) (closedBall (-(R:ℂ)) a) ∧
      ∀ s ∈ closedBall (-(R:ℂ)) a,
        ‖(endpointFamily ell a R B s).1-1‖ ≤ C/Real.sqrt R ∧
        ‖(endpointFamily ell a R B s).2-1‖ ≤ C/Real.sqrt R ∧
        (0 ≤ (ExteriorJost.damping s 1).re →
          (endpointFamily ell a R B s).1 =
            ExteriorJost.outgoingJost .axial ell (1/R) 1 s (Real.pi+gap R)/Complex.exp (-s*matchingPoint R) ∧
          (endpointFamily ell a R B s).2 =
            ExteriorJost.outgoingPrime .axial ell (1/R) 1 s (Real.pi+gap R)/(-s*Complex.exp (-s*matchingPoint R))) := by
  obtain ⟨R0,C,hR0,hC,herror⟩ := actual_endpoint_sqrt_error ell hell ha hB
  refine ⟨max R0 (8*(a+1)),C,lt_of_lt_of_le hR0 (le_max_left _ _),hC,?_⟩
  intro R hR
  have hR8 : 8*(a+1) ≤ R := (le_max_right _ _).trans hR
  refine ⟨endpoint_family_analytic ell hell ha hR8 (lt_of_le_of_lt (le_max_left _ _) hB),?_⟩
  intro s hs
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have he := herror R s ((le_max_left _ _).trans hR) hn
  exact ⟨he.1,he.2,endpoint_family_physical_bank ell hell ha hR8 hB hn⟩

/-- Planted exact free solution: both reciprocal modes have their
correct independent constants. This is a control, not physical RW data. -/
theorem known_free_modes (k : ℂ) (t : ℝ) :
    plusMode k (fun u => Complex.exp (k*(u:ℂ))) (fun u => Complex.exp (k*(u:ℂ))) t = 2 ∧
    minusMode k (fun u => Complex.exp (k*(u:ℂ))) (fun u => Complex.exp (k*(u:ℂ))) t = 0 := by
  constructor
  · unfold plusMode
    rw [show Complex.exp (k*(t:ℂ))+Complex.exp (k*(t:ℂ)) = 2*Complex.exp (k*(t:ℂ)) by ring]
    rw [show Complex.exp (-k*(t:ℂ))*(2*Complex.exp (k*(t:ℂ))) =
      2*(Complex.exp (-k*(t:ℂ))*Complex.exp (k*(t:ℂ))) by ring,←Complex.exp_add]
    simp only [neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]
  · simp [minusMode]

theorem wrong_prime_normalization_rejected : ‖(-1:ℂ)-1‖ = 2 := by norm_num

end RWZ.ExteriorMatchingEndpoint
