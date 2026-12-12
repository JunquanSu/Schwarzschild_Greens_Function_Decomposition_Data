import RWZ.SphericalSheetSeparationActual
import RWZ.LowFrequencyAmplitudePerturbation

namespace RWZ
open Polynomial Finset Filter
open scoped Topology

theorem spherical_sheet_polynomial_upper (Q : ℂ[X]) (n : ℕ)
    (hn : Q.natDegree ≤ n) (z : ℂ) :
    ‖Q.eval z‖ ≤ (∑ j ∈ range (n+1), ‖Q.coeff j‖)*(1+‖z‖)^n := by
  rw [Polynomial.eval_eq_sum_range' (hn.trans_lt (Nat.lt_succ_self n))]
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have hjn : j ≤ n := by have := mem_range.mp hj; omega
  have hp : ‖z‖^j ≤ (1+‖z‖)^n :=
    (pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 1+‖z‖) j).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg z] : 1 ≤ 1+‖z‖) hjn)
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

/-- Literal finite actual residual polynomial quotient. This does not
substitute a model residual for the physical RW comparison coefficient. -/
noncomputable def sphericalSheetResidualQuotient (ell : ℕ) (z : ℂ) : ℂ :=
  ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval z/
    (lowFrequencyAmplitudeComplexPolynomial ell).eval z

theorem spherical_sheet_actual_residual_quotient_bound (ell : ℕ) (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ Z : ℂ, Z ∈ exteriorAnalyticDomain → Z.re=A →
        ‖sphericalSheetResidualQuotient ell (-(ν:ℂ)*exteriorAnalyticRho Z)‖ ≤ B := by
  classical
  let Q := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  let S : ℝ := ∑ j ∈ range (ell+1), ‖Q.coeff j‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j hj => norm_nonneg _)
  have hdeg : Q.natDegree ≤ ell := by
    simpa [Q] using low_frequency_amplitude_residual_degree ell
  obtain ⟨c,hc,he⟩ := spherical_sheet_actual_polynomial_lower ell A
  refine ⟨(S+1)/c,div_pos (by linarith) hc,?_⟩
  filter_upwards [he] with ν hν Z hZ hA
  let z := -(ν:ℂ)*exteriorAnalyticRho Z
  let W := (1+‖z‖)^ell
  have hW : 0 < W := pow_pos (by positivity) _
  have hl : c*W ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ := hν Z hZ hA
  have hden : 0 < ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ :=
    lt_of_lt_of_le (mul_pos hc hW) hl
  have hu : ‖Q.eval z‖ ≤ S*W := spherical_sheet_polynomial_upper Q ell hdeg z
  have hv : W ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖/c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hl
  change ‖Q.eval z/(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ ≤ _
  rw [norm_div]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ S*W := hu
    _ ≤ (S+1)*W := by nlinarith [hW.le]
    _ ≤ (S+1)*(‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖/c) :=
      mul_le_mul_of_nonneg_left hv (by linarith)
    _ = _ := by ring

end RWZ
