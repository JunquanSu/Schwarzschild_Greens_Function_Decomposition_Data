import RWZ.QNMSharpRadialOutgoing
import RWZ.QNMSharpRadialNegative

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 1200000

/-- Actual collar bound supplies all coefficient size premises. No
incoming/outgoing asymptotic estimate is assumed here. -/
theorem actual_up_coordinates_ready (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : ExteriorCollar.farHeight<B) :
    ∃E : ℝ,0<E ∧ ∀R : ℝ,PhysicalIncidenceProjector.threshold .axial ell a≤R →
      ∀s : ℂ,‖s+(R:ℂ)‖≤a → ‖upCoordinates ell a R B s‖≤E := by
  obtain ⟨K,hK,hb⟩ := ExteriorCollar.collar_family_uniform_bound .axial ell hell ha hB
  refine ⟨Real.exp 2*K,by positivity,?_⟩
  intro R hR s hs
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hsb
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith [hd.2.1]
  have hn : ‖QNMActualRadial.normalizedState ell a R B s (1/R)‖≤K := by
    have he : QNMActualRadial.normalizedState ell a R B s (1/R)=
        horizonCriticalTransferJ (ExteriorCollar.collarFamily .axial ell a R B 1 s) := by
      simp only [QNMActualRadial.normalizedState,QNMActualRadial.actual_initial,QNMActualRadial.seed,
        horizon_critical_transfer_J_apply]
      apply Prod.ext
      · rfl
      · dsimp only; field_simp [hd.2.2.2.1]; ring
    rw [he,horizon_critical_transfer_J_norm]
    exact hb R 1 s hd.2.1 (Or.inl rfl) hsb
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (positive_anchor_conditioning ha.le hRo hs) hn (norm_nonneg _) (Real.exp_pos _).le)

/-- ACTUAL continued-UP dominant amplitude, BOTH rows, WHOLE fixed disk.
The free outgoing coefficient is fixed by W[Down,UP]=-2s, not by the
critical matching model. The primitive same finite real propagation
error is already O(1/R) and is retained at that strength. -/
theorem actual_positive_error_sharp (ell : ℕ) (hell : 2≤ell)
    {a B X : ℝ} (ha : 0<a) (hB : ExteriorCollar.farHeight<B) (hX : 0<X) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖QNMActualRadial.weightedState ell a R B s X-((1,-1):RadialState)‖≤C/R := by
  obtain ⟨E,hE,hb⟩ := actual_up_coordinates_ready ell hell ha hB
  obtain ⟨M,hM,hfree⟩ := QNMActualRadial.actual_free_error ell hell ha hB
  let Q := potentialMass (physicalPotential .axial ell)
  let Ci := 16*E*(Real.exp 2)^2*Q
  let C := 2*M*Q+Ci+E/X
  have hQ : 0≤Q := integral_nonneg fun t=>abs_nonneg _
  have hthreshold : 0<PhysicalIncidenceProjector.threshold .axial ell a := by
    dsimp [PhysicalIncidenceProjector.threshold]; linarith
  refine ⟨max (PhysicalIncidenceProjector.threshold .axial ell a) (1/X),C,
    lt_of_lt_of_le hthreshold (le_max_left _ _),by dsimp [C,Ci]; positivity,?_⟩
  intro R hR s hs
  have hRj := (le_max_left _ _).trans hR
  have hRX : 1/X≤R := (le_max_right _ _).trans hR
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hRj hsb
  have hRp : 0<R := hd.1
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith [hd.2.1]
  have hAX : 1/R≤X := (div_le_iff₀ hRp).mpr (by
    have hh := (div_le_iff₀ hX).mp hRX
    nlinarith)
  have hc := hb R hRj s hs
  have he : ‖(upCoordinates ell a R B s).2-1‖≤Ci/R := actual_outgoing_coefficient_error ell hell ha hRj hB hs hc
  have hframe := forward_frame_error hRp hX (show 2*a≤R by linarith [hd.2.1]) hs hc he
  have hid : Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) (upCoordinates ell a R B s))=
      QNMActualRadial.freeModel ell a R B s X := by
    rw [QNMActualHorizon.positive_weighted_frame,up_coordinates_dictionary ell a R B s hd.2.2.2.1]
    simp only [QNMActualRadial.freeModel,Prod.fst,Prod.snd]
    apply Prod.ext <;> dsimp only <;> ring
  rw [hid] at hframe
  have hprop : ‖QNMActualRadial.weightedState ell a R B s X-QNMActualRadial.freeModel ell a R B s X‖≤(2*M*Q)/R := by
    apply (hfree R hd.2.1 s hs X hAX).trans
    calc
      _ ≤ M*Q/(R/2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((horizon_critical_outer_leg_disk ha.le hRo hs).2.1)
      _ = _ := by ring
  calc
    _ ≤ ‖QNMActualRadial.weightedState ell a R B s X-QNMActualRadial.freeModel ell a R B s X‖+
        ‖QNMActualRadial.freeModel ell a R B s X-((1,-1):RadialState)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*M*Q)/R+(Ci+E/X)/R := add_le_add hprop hframe
    _ = C/R := by dsimp [C]; ring

end RWZ.QNMSharpRadial
