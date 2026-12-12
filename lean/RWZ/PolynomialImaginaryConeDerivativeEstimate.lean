import RWZ.PolynomialImaginaryConeDerivativeAlgebra

namespace RWZ.PolynomialImaginaryConeDerivative
open Complex Polynomial Finset

/-- Explicit finite coefficient sum, including the zero polynomial. -/
noncomputable def coefficientMass (Q : ℂ[X]) : ℝ :=
  ∑j∈range (Q.natDegree+1),‖Q.coeff j‖

theorem coefficientMass_nonneg (Q : ℂ[X]) : 0≤coefficientMass Q :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- Standard finite evaluation upper bound. The degree premise is proved
for the actual numerator by numerator_degree in the final consumer. -/
theorem eval_norm_upper (Q : ℂ[X]) (N : ℕ) (hN : Q.natDegree≤N) (w : ℂ) :
    ‖Q.eval w‖≤coefficientMass Q*(1+‖w‖)^N := by
  rw [Polynomial.eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  unfold coefficientMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjN : j≤N := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hN
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg w) (by linarith : ‖w‖≤1+‖w‖) j).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg w] : 1≤1+‖w‖) hjN)

noncomputable def quotientConstant (P : ℂ[X]) : ℝ :=
  coefficientMass (numerator P)/PolynomialImaginaryConeBound.lowerCoefficient P+1

/-- A proved nonzero denominator AND the requested decaying quotient,
using the explicit finite numerator mass and frozen root-product constant. -/
theorem cone_estimate_with_constants (P : ℂ[X]) (hp : P≠0)
    (hi : ∀y : ℝ,P.eval (Complex.I*(y:ℂ))≠0) :
    ∃δ : ℝ,0<δ ∧0<quotientConstant P ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      P.eval w≠0 ∧‖(numerator P).eval w/P.eval w‖≤quotientConstant P/(1+‖w‖) := by
  obtain ⟨δ,hδ,hc,hd⟩ := PolynomialImaginaryConeBound.lower_bound_with_coefficient P hp hi
  have hm := coefficientMass_nonneg (numerator P)
  have hC : 0<quotientConstant P := by
    unfold quotientConstant
    exact add_pos_of_nonneg_of_pos (div_nonneg hm hc.le) zero_lt_one
  refine ⟨δ,hδ,hC,?_⟩
  intro w hw
  have hb : 0<1+‖w‖ := by positivity
  have hl := hd w hw
  have hv : 0<‖P.eval w‖ := (mul_pos hc (pow_pos hb _)).trans_le hl
  refine ⟨norm_pos_iff.mp hv,?_⟩
  by_cases hn : P.natDegree=0
  · rw [numerator_zero_of_degree_zero P hn]
    simp only [Polynomial.eval_zero,zero_div,norm_zero]
    exact div_nonneg hC.le hb.le
  · have hdegree : P.natDegree-1+1=P.natDegree := by omega
    have hu := eval_norm_upper (numerator P) (P.natDegree-1) (numerator_degree P) w
    have hpow : (1+‖w‖)^(P.natDegree-1)*(1+‖w‖)=(1+‖w‖)^P.natDegree := by
      rw [←pow_succ,hdegree]
    rw [norm_div]
    apply (div_le_div_iff₀ hv hb).mpr
    calc
      _≤(coefficientMass (numerator P)*(1+‖w‖)^(P.natDegree-1))*(1+‖w‖) :=
        mul_le_mul_of_nonneg_right hu hb.le
      _=coefficientMass (numerator P)*(1+‖w‖)^P.natDegree := by rw [mul_assoc,hpow]
      _=(coefficientMass (numerator P)/PolynomialImaginaryConeBound.lowerCoefficient P)*
          (PolynomialImaginaryConeBound.lowerCoefficient P*(1+‖w‖)^P.natDegree) := by
        field_simp [hc.ne']
        ring
      _≤(coefficientMass (numerator P)/PolynomialImaginaryConeBound.lowerCoefficient P)*‖P.eval w‖ :=
        mul_le_mul_of_nonneg_left hl (div_nonneg hm hc.le)
      _≤quotientConstant P*‖P.eval w‖ :=
        mul_le_mul_of_nonneg_right (by unfold quotientConstant; linarith) (norm_nonneg _)

end RWZ.PolynomialImaginaryConeDerivative
