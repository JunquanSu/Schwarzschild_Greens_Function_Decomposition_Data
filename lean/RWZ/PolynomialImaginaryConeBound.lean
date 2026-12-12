import RWZ.PolynomialImaginaryConeBoundProduct

namespace RWZ.PolynomialImaginaryConeBound
open Complex Polynomial

/-- Main generic API. The positive constants are constructed from finite
roots and the leading coefficient; the conclusion is the entire cone. -/
theorem polynomial_lower_bound (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∃δ c : ℝ,0<δ ∧0<c ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      c*(1+‖w‖)^P.natDegree≤‖P.eval w‖ := by
  obtain ⟨δ,hδ,hc,hd⟩ := lower_bound_with_coefficient P hp hi
  exact ⟨δ,lowerCoefficient P,hδ,hc,hd⟩

/-- Nonvanishing follows from the derived quantitative estimate. -/
theorem polynomial_nonzero_on_cone (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∃δ : ℝ,0<δ ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →P.eval w≠0 := by
  obtain ⟨δ,c,hδ,hc,hd⟩ := polynomial_lower_bound P hp hi
  refine ⟨δ,hδ,?_⟩
  intro w hw
  have hn : 0<‖P.eval w‖ := (mul_pos hc (pow_pos (by positivity) _)).trans_le (hd w hw)
  exact norm_pos_iff.mp hn

end RWZ.PolynomialImaginaryConeBound
