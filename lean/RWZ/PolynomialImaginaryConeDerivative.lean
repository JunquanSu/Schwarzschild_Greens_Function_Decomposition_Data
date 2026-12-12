import RWZ.PolynomialImaginaryConeDerivativeEstimate

namespace RWZ.PolynomialImaginaryConeDerivative
open Complex Polynomial

/-- Exact requested whole-cone quotient bound. All degree cancellation,
finite numerator upper and denominator lower bounds are derived internally. -/
theorem quotient_bound (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∃δ C : ℝ,0<δ ∧0<C ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      ‖(numerator P).eval w/P.eval w‖≤C/(1+‖w‖) := by
  obtain ⟨δ,hδ,hC,hd⟩ := cone_estimate_with_constants P hp hi
  exact ⟨δ,quotientConstant P,hδ,hC,fun w hw => (hd w hw).2⟩

/-- This is n-w*P'/P, with n=natDegree P; it is not merely P'/P. -/
theorem degree_corrected_log_derivative_bound (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∃δ C : ℝ,0<δ ∧0<C ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      ‖(P.natDegree:ℂ)-w*(P.derivative.eval w/P.eval w)‖≤C/(1+‖w‖) := by
  obtain ⟨δ,hδ,hC,hd⟩ := cone_estimate_with_constants P hp hi
  refine ⟨δ,quotientConstant P,hδ,hC,?_⟩
  intro w hw
  rw [←quotient_identity P w (hd w hw).1]
  exact (hd w hw).2

end RWZ.PolynomialImaginaryConeDerivative
