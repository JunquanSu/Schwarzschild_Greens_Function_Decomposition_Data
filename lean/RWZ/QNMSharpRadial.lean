import RWZ.QNMSharpRadialCauchy

/-! Actual exact-W normalization sharpening. BOTH spatial rows are
controlled by actual ODEs, never by differentiating a pointwise O bound.
All rates below are unconditional on the stated physical disk domain. -/
namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem actual_incoming_coefficient_ready (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖(horizonRegularizedLeadingCoordinates ell hell R s).1-PhysicalIncidenceProjector.factor s‖≤C/R := by
  obtain ⟨R0,Cc,hR0,hCc,hb⟩ := QNMActualHorizon.actual_anchor_ready ell hell ha
  let E := horizonRegularizedLeadingTargetBound a+Cc
  let Q := potentialMass (physicalPotential .axial ell)
  have hQ : 0≤Q := integral_nonneg fun t=>abs_nonneg _
  have hE : 0<E := by dsimp [E,horizonRegularizedLeadingTargetBound,horizonRegularizedLeadingPhaseBound]; positivity
  refine ⟨R0,16*E*(Real.exp 2)^2*Q+1,hR0,by positivity,?_⟩
  intro R hR s hs
  obtain ⟨hRj,_,hb'⟩ := hb R hR
  have he := actual_incoming_coefficient_error ell hell ha hRj hs (hb' s hs).2.1
  have hRp := (PhysicalIncidenceProjector.disk_domain .axial ell ha hRj
    (show s∈closedBall (-(R:ℂ)) a by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs)).1
  exact he.trans (div_le_div_of_nonneg_right (by linarith : 16*E*(Real.exp 2)^2*Q≤16*E*(Real.exp 2)^2*Q+1) hRp.le)

theorem actual_outgoing_coefficient_ready (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : ExteriorCollar.farHeight<B) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖ExteriorCriticalReturn.outgoingPlane ell a R B s-1‖≤C/R := by
  obtain ⟨E,hE,hb⟩ := actual_up_coordinates_ready ell hell ha hB
  let Q := potentialMass (physicalPotential .axial ell)
  have hQ : 0≤Q := integral_nonneg fun t=>abs_nonneg _
  have hRp : 0<PhysicalIncidenceProjector.threshold .axial ell a := by
    dsimp [PhysicalIncidenceProjector.threshold]; linarith
  refine ⟨PhysicalIncidenceProjector.threshold .axial ell a,16*E*(Real.exp 2)^2*Q+1,hRp,by positivity,?_⟩
  intro R hR s hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR
    (show s∈closedBall (-(R:ℂ)) a by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs)
  have he := actual_outgoing_coefficient_error ell hell ha hR hB hs (hb R hR s hs)
  rw [up_coordinates_dictionary ell a R B s hd.2.2.2.1] at he
  exact he.trans (div_le_div_of_nonneg_right (by linarith : 16*E*(Real.exp 2)^2*Q≤16*E*(Real.exp 2)^2*Q+1) hd.1.le)

/-- Minimal Hhat BOTH-row handoff, exact original family and factor. -/
theorem actual_negative_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖QNMActualHorizon.negativeWeighted ell hell R s X-
        (PhysicalIncidenceProjector.factor s,PhysicalIncidenceProjector.factor s)‖≤C/R := by
  simpa only [QNMActualHorizon.target_factor] using actual_negative_error_sharp ell hell ha hX

/-- Minimal UP BOTH-row handoff, SAME frozen AR1 fixed-height family. -/
theorem actual_positive_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖QNMActualRadial.fixedWeightedState ell a R s X-((1,-1):RadialState)‖≤C/R :=
  actual_positive_error_sharp ell hell ha (by unfold QNMActualRadial.fixedHeight; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)) hX

/-- Genuine bank identification keeps its closed damping condition.
No whole-disk family is silently relabeled across the imaginary cut. -/
theorem actual_positive_physical_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      0≤(ExteriorJost.damping s 1).re →
      ‖Complex.exp (s*(X:ℂ)) • (ContinuedUP.value .axial ell 1 s X,ContinuedUP.first .axial ell 1 s X/s)-
        ((1,-1):RadialState)‖≤C/R := by
  obtain ⟨Rs,C,hRs,hC,hb⟩ := actual_positive_ready ell hell ha hX
  refine ⟨max Rs (8*(a+1)),C,lt_of_lt_of_le hRs (le_max_left _ _),hC,?_⟩
  intro R hR s hs hd
  have he := hb R ((le_max_left _ _).trans hR) s hs
  have hg : 8*(a+1)≤R := (le_max_right _ _).trans hR
  simpa only [QNMActualRadial.fixedWeightedState,
    QNMActualRadial.actual_weighted_physical_plus_bank ell hell ha hg
      (show ExteriorCollar.farHeight<QNMActualRadial.fixedHeight by unfold QNMActualRadial.fixedHeight; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)) hs hd] using he

end RWZ.QNMSharpRadial
