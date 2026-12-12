import RWZ.SpectralContourCompletionUpperStar
import RWZ.SpecialFrequencyStrengthContourPrimitive

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

noncomputable def upperPrimitive (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) : ℂ→ℂ :=
  strengthContourPrimitive (upperIntegrand p ell hell T X Y) I

/-- The SAME literal primitive works on every compact nonzero closed
upper path. Its analytic star buffer is derived from actual physical
W/holomorphy, including the real endpoints. -/
theorem actual_upper_primitive_on_compact (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : ∀ z∈K,0≤z.im ∧ z≠0) :
    ∀ z∈K,HasDerivAt (upperPrimitive p ell hell T X Y) (upperIntegrand p ell hell T X Y z) z := by
  obtain ⟨S,hS,hstar,hKS,ha⟩ := actual_upper_star_buffer p ell hell T X Y hK hKU
  intro z hz
  exact strength_contour_construct_primitive hS hstar
    (fun w hw => (ha w hw).differentiableAt.hasDerivAt) ha.deriv.continuousOn (hKS hz)

/-- True finite FTC for an actual frequency curve, with its literal
tangent. Final connected-path consumers construct these geometric curve
inputs; no physical primitive/homotopy conclusion is assumed. -/
theorem actual_upper_curve_FTC (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    (γ γ' : ℝ→ℂ) (hγ : Continuous γ) (hγ' : Continuous γ')
    (hD : ∀ t : ℝ,HasDerivAt γ (γ' t) t) (a b : ℝ)
    (hU : ∀ t∈uIcc a b,0≤(γ t).im ∧ γ t≠0) :
    IntervalIntegrable (fun t => γ' t • upperIntegrand p ell hell T X Y (γ t)) volume a b ∧
      (∫ t in a..b,γ' t • upperIntegrand p ell hell T X Y (γ t))=
        upperPrimitive p ell hell T X Y (γ b)-upperPrimitive p ell hell T X Y (γ a) := by
  have hK : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image hγ
  have hp := actual_upper_primitive_on_compact p ell hell T X Y hK
    (fun z hz => by obtain ⟨t,ht,rfl⟩ := hz;exact hU t ht)
  have hc : ContinuousOn (fun t => upperIntegrand p ell hell T X Y (γ t)) (uIcc a b) := by
    intro t ht
    exact ((actual_upper_boundary_analytic p ell hell T X Y (hU t ht).1 (hU t ht).2).continuousAt.comp
      hγ.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun t => γ' t • upperIntegrand p ell hell T X Y (γ t)) volume a b :=
    (hγ'.continuousOn.smul hc).intervalIntegrable
  refine ⟨hint,?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
  intro t ht
  exact (hp (γ t) ⟨t,ht,rfl⟩).scomp t (hD t)

end RWZ.SpectralContourCompletion
