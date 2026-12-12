import RWZ.QNMActualHorizonAnalytic

/-! Actual RW gap-free hatted horizon, both normalized rows, any FIXED
nonzero real observer, WHOLE high fixed frequency disks. Consumes actual
HRL and the same finite physical propagator. No N1, root, excitation,
QNM enumeration, polar transfer or NIA density conclusion is asserted. -/

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter Metric
open scoped Topology

/-- Positive fixed observer: actual analytic family and BOTH-row rate,
including all horizon lattice points; no division by factor. -/
theorem actual_positive_ready (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s=>positiveWeighted ell hell R s X) (closedBall (-(R:ℂ)) a) ∧
      ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
        ‖positiveWeighted ell hell R s X-(outgoingTarget s,-outgoingTarget s)‖≤C/sqrt R := by
  obtain ⟨Rr,C,hRr,hC,hb⟩ := actual_positive_error ell hell ha hX
  refine ⟨max Rr (PhysicalIncidenceProjector.threshold .axial ell a),C,
    lt_of_lt_of_le hRr (le_max_left _ _),hC,?_⟩
  intro R hR
  exact ⟨actual_positive_analytic ell hell ha ((le_max_right _ _).trans hR) X,
    hb R ((le_max_left _ _).trans hR)⟩

/-- Negative fixed observer: BOTH rows have incoming sign +, derived by
reflection of the actual ODE, not by an assigned asymptotic convention. -/
theorem actual_negative_ready (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s=>negativeWeighted ell hell R s X) (closedBall (-(R:ℂ)) a) ∧
      ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
        ‖negativeWeighted ell hell R s X-(incomingTarget s,incomingTarget s)‖≤C/sqrt R := by
  obtain ⟨Rr,C,hRr,hC,hb⟩ := actual_negative_error ell hell ha hX
  refine ⟨max Rr (PhysicalIncidenceProjector.threshold .axial ell a),C,
    lt_of_lt_of_le hRr (le_max_left _ _),hC,?_⟩
  intro R hR
  exact ⟨actual_negative_analytic ell hell ha ((le_max_right _ _).trans hR) X,
    hb R ((le_max_left _ _).trans hR)⟩

/-- Minimal actual raw-row API for positive observers. -/
theorem actual_positive_rows (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖Complex.exp (s*(X:ℂ))*(PhysicalIncidenceProjector.hatState .axial ell hell R X s).1-
        outgoingTarget s‖≤C/sqrt R ∧
      ‖Complex.exp (s*(X:ℂ))*((PhysicalIncidenceProjector.hatState .axial ell hell R X s).2/s)+
        outgoingTarget s‖≤C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_positive_error ell hell ha hX
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs
  have hh := hb R hR s hs
  constructor
  · exact (norm_fst_le (positiveWeighted ell hell R s X-(outgoingTarget s,-outgoingTarget s))).trans hh
  · simpa only [positiveWeighted,normalizedState,state,Prod.smul_mk,smul_eq_mul,
      Prod.snd_sub,sub_neg_eq_add] using
      (norm_snd_le (positiveWeighted ell hell R s X-(outgoingTarget s,-outgoingTarget s))).trans hh

/-- Minimal actual raw-row API for negative observers. -/
theorem actual_negative_rows (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖Complex.exp (-s*(X:ℂ))*(PhysicalIncidenceProjector.hatState .axial ell hell R X s).1-
        incomingTarget s‖≤C/sqrt R ∧
      ‖Complex.exp (-s*(X:ℂ))*((PhysicalIncidenceProjector.hatState .axial ell hell R X s).2/s)-
        incomingTarget s‖≤C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_negative_error ell hell ha hX
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs
  have hh := hb R hR s hs
  exact ⟨(norm_fst_le (negativeWeighted ell hell R s X-(incomingTarget s,incomingTarget s))).trans hh,
    (norm_snd_le (negativeWeighted ell hell R s X-(incomingTarget s,incomingTarget s))).trans hh⟩

end RWZ.QNMActualHorizon
