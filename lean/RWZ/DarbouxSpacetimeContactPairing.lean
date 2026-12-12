import RWZ.DarbouxSpacetimeContactRegularity

/-! Integral algebra after the independently owned parameter chain.
The actual consumer derives every helper premise from Phi and frozen operators. -/
namespace RWZ.DarbouxSpacetimeContact
open MeasureTheory
open scoped Topology ContDiff

/-- A compact TOTAL derivative cancels the parameter row, leaving PLUS
contact and the literal adjoint mixed-test integral. -/
theorem integrate_contact (C : ℂ) (S G O P Z M : ℝ → ℂ)
    (Φ : ℝ×ℝ → ℂ) (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (hM : Integrable M)
    (hchain : ∀ z, HasDerivAt G (O z+P z) z)
    (hpoint : ∀ z, C*Z z=O z+S z*G z+Φ (z,z))
    (hmixed : ∀ z, M z= -P z+S z*G z) :
    C*(∫ X, Z X)=(∫ X, M X)+(∫ X, Φ (X,X)) := by
  obtain ⟨hdi,hzero⟩ := compact_derivative_integral hG hGc
  have hdelta := diagonal_integrable hΦ hΦc
  have he (z : ℝ) : C*Z z=deriv G z+M z+Φ (z,z) := by
    rw [(hchain z).deriv,hmixed z,hpoint z]
    ring
  calc
    C*(∫ X, Z X)=(∫ X, C*Z X) := (integral_const_mul C Z).symm
    _ = ∫ X, deriv G X+M X+Φ (X,X) := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = (∫ X, deriv G X)+(∫ X, M X)+(∫ X, Φ (X,X)) := by
      exact (integral_add (f := fun X => deriv G X+M X) (g := fun X => Φ (X,X))
        (hdi.add hM) hdelta).trans
          (congrArg (fun z : ℂ => z+(∫ X, Φ (X,X))) (integral_add hdi hM))
    _ = _ := by rw [hzero,zero_add]

end RWZ.DarbouxSpacetimeContact
