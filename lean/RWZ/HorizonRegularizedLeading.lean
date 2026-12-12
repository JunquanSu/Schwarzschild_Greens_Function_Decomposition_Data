import RWZ.HorizonRegularizedLeadingRate

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- Locke's r=-exp(-s/R)*V2; its reciprocal is the projector correction
kappa=-exp(s/R)/V2 used in the actual error decomposition. -/
noncomputable def horizonRegularizedLeadingComponentRatio
    (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) : ℂ :=
  -horizonRegularizedLeadingV2 ell hell R s/horizonRegularizedLeadingE s R

theorem horizon_regularized_leading_component_ratio_dictionary
    (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    horizonRegularizedLeadingComponentRatio ell hell R s=
      -Complex.exp (s*(-(1/(R:ℂ))))*horizonRegularizedLeadingV2 ell hell R s := by
  simp only [horizonRegularizedLeadingComponentRatio,div_eq_mul_inv]
  rw [horizon_regularized_leading_E_inverse_dictionary]
  ring

theorem horizon_regularized_leading_ratio_reciprocal
    (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    horizonRegularizedLeadingRatio ell hell R s=
      (horizonRegularizedLeadingComponentRatio ell hell R s)⁻¹ := by
  simp only [horizonRegularizedLeadingRatio,horizonRegularizedLeadingComponentRatio,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv]
  ring

theorem horizon_regularized_leading_component_ratio_error
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈closedBall (-(R:ℂ)) a) :
    ‖horizonRegularizedLeadingComponentRatio ell hell R s-1‖≤8*horizonRegularizedLeadingMass ell/R ∧
      ‖horizonRegularizedLeadingComponentRatio ell hell R s-1‖≤(1/2:ℝ) := by
  have he : horizonRegularizedLeadingComponentRatio ell hell R s-1=
      -(horizonRegularizedLeadingV2 ell hell R s/horizonRegularizedLeadingE s R+1) := by
    unfold horizonRegularizedLeadingComponentRatio
    ring
  rw [he,norm_neg]
  exact ⟨horizon_regularized_leading_companion_error ell hell ha hR hs,
    (PhysicalIncidenceProjector.companion_unit_errors .axial ell hell ha hR hs).2⟩

/-- Consumer facade: BOTH actual hatted-horizon rows at X0=-1/R in the
GLOBAL exp(+-sX) coefficient basis, uniformly through the lattice. -/
theorem horizon_regularized_leading_actual_rows (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0<a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ‖(horizonRegularizedLeadingCoordinates ell hell R s).1-(1-(horizonPeriodLeadingMu s)⁻¹^2)‖≤C/sqrt R ∧
      ‖(horizonRegularizedLeadingCoordinates ell hell R s).2-2*Complex.I*(horizonPeriodLeadingMu s)⁻¹‖≤C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_regularized_leading_actual_error ell hell ha
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs
  have h := hb R hR s hs
  have h1 := (norm_fst_le _).trans h
  have h2 := (norm_snd_le _).trans h
  simpa only [Prod.fst_sub,Prod.snd_sub,horizonRegularizedLeadingTarget,Prod.fst,Prod.snd]
    using And.intro h1 h2

end RWZ
