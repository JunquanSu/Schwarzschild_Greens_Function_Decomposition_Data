import RWZ.SpectralContourRefinementLeftContactPaths

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ASFrequencyIndentation
open scoped Topology

/-- Actual same-radius finite split, with all quarter integrals genuine
Bochner integrals and a derived O(r) FULL half-circle bound. No physical
W/nonresonance, L1, split or norm conclusion is supplied as an input. -/
theorem actual_finite_half_split (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧ ∀ r : ℝ,0<r → r≤ε →
      (∀ upper left : Bool,
        IntervalIntegrable (fullDensity p ell hell upper left T X Y r) volume (hi left) (lo left) ∧
        IntervalIntegrable (directDensity p ell hell upper T X Y r) volume (hi left) (lo left) ∧
        IntervalIntegrable (reflectedDensity p ell hell upper left T X Y r) volume (hi left) (lo left)) ∧
      (∀ upper : Bool,fullArc p ell hell upper T X Y r=
        HorizonOriginDirect.originArcLeft p ell hell upper T X Y r+reflectedArc p ell hell upper T X Y r) ∧
      (∀ upper : Bool,‖fullArc p ell hell upper T X Y r‖≤C*r) := by
  obtain ⟨ε,K,hε,hK,hg⟩ := actual_density_control p ell hell T X Y
  refine ⟨ε,K*Real.pi,hε,mul_pos hK Real.pi_pos,?_⟩
  intro r hr hre
  have hI (upper left : Bool) :
      IntervalIntegrable (fullDensity p ell hell upper left T X Y r) volume (hi left) (lo left) ∧
      IntervalIntegrable (directDensity p ell hell upper T X Y r) volume (hi left) (lo left) ∧
      IntervalIntegrable (reflectedDensity p ell hell upper left T X Y r) volume (hi left) (lo left) := by
    have h := hg upper left r hr hre
    exact ⟨(h.1.intervalIntegrable_of_Icc (quarter_order left).2.1).symm,
      h.2.1.intervalIntegrable _ _,(h.2.2.1.intervalIntegrable_of_Icc (quarter_order left).2.1).symm⟩
  have hQ (upper left : Bool) : fullQuarterArc p ell hell upper left T X Y r=
      directQuarterArc p ell hell upper left T X Y r+reflectedQuarterArc p ell hell upper left T X Y r := by
    have h := hI upper left
    unfold fullQuarterArc directQuarterArc reflectedQuarterArc
    rw [←intervalIntegral.integral_add h.2.1 h.2.2]
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ hθ
    rw [uIoc_of_ge (quarter_order left).2.1] at hθ
    exact (hg upper left r hr hre).2.2.2.1 θ ⟨hθ.1.le,hθ.2⟩
  have hD (upper : Bool) : directQuarterArc p ell hell upper true T X Y r+
      directQuarterArc p ell hell upper false T X Y r=HorizonOriginDirect.originArcLeft p ell hell upper T X Y r := by
    have hc := (hg upper true r hr hre).2.1
    have hDa : IntervalIntegrable (directDensity p ell hell upper T X Y r) volume Real.pi (Real.pi/2) := hc.intervalIntegrable _ _
    have hDb : IntervalIntegrable (directDensity p ell hell upper T X Y r) volume (Real.pi/2) 0 := hc.intervalIntegrable _ _
    have ha := intervalIntegral.integral_add_adjacent_intervals hDa hDb
    simpa only [directQuarterArc,lo,hi,↓reduceIte,directDensity,HorizonOriginDirect.originArcLeft,
      ASFrequencyIndentation.density,kPoint,kTangent] using ha
  have hb (upper left : Bool) : ‖fullQuarterArc p ell hell upper left T X Y r‖≤K*r*(Real.pi/2) := by
    have ha := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=hi left) (b:=lo left) (f:=fullDensity p ell hell upper left T X Y r) (C:=K*r) (by
        intro θ hθ
        rw [uIoc_of_ge (quarter_order left).2.1] at hθ
        exact (hg upper left r hr hre).2.2.2.2 θ ⟨hθ.1.le,hθ.2⟩)
    have he : |lo left-hi left|=Real.pi/2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (quarter_order left).2.1)]
      cases left <;> dsimp [lo,hi] <;> ring
    exact ha.trans_eq (by rw [he])
  refine ⟨hI,?_,?_⟩
  · intro upper
    dsimp only [fullArc,reflectedArc]
    rw [hQ,hQ]
    linear_combination hD upper
  · intro upper
    unfold fullArc
    calc
      _ ≤ ‖fullQuarterArc p ell hell upper true T X Y r‖+‖fullQuarterArc p ell hell upper false T X Y r‖ := norm_add_le _ _
      _ ≤ K*r*(Real.pi/2)+K*r*(Real.pi/2) := add_le_add (hb upper true) (hb upper false)
      _ = _ := by ring

end RWZ.SpectralContourRefinement.LeftContact
