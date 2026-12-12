import RWZ.OriginRadialLogBasis

namespace RWZ.OriginRadialLog
open Set Filter Complex
open scoped Topology

/-- Actual two-row radial state equations and ordered X-Wronskian of the
explicit reduction-of-order column. This predicate is only a conclusion. -/
def BasisFacts (L : ℝ) (ν : ℂ) (T : ℂ→ℂ) (r : ℂ) : Prop :=
  HasDerivAt (basisValue L ν T) ((r/(r-1))*basisFirst L ν T r) r ∧
  HasDerivAt (basisFirst L ν T)
    ((r/(r-1))*(ν^2+complexRWPotential L r)*basisValue L ν T r) r ∧
  RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r)
    (basisValue L ν T r) (basisFirst L ν T r)=1

private theorem actual_basis_at (L : ℝ) (ν : ℂ) {logBranch : ℂ→ℂ} {r : ℂ}
    (hs : originCoefficientScale L ν*‖r‖<1) (h0 : r≠0) (h1 : r-1≠0)
    (ha : originRegularSum L ν r≠0)
    (hp : HasDerivAt (primitive L ν) (tail L ν 5 r) r)
    (hl : HasDerivAt logBranch r⁻¹ r) :
    BasisFacts L ν (logarithmicPrimitive L ν logBranch) r := by
  have hT := logarithmic_primitive_hasDeriv L ν h0 hp hl
  exact ⟨basis_value_hasDeriv L ν hs h0 h1 ha hT,
    basis_first_hasDeriv L ν hs h0 h1 ha hT,
    actual_ordered_wronskian L ν _ h0 ha⟩

/-- One actual positive radius gives all three actual bases. The only point
premises are the natural punctured branch domains. -/
theorem actual_three_branch_bases (L : ℝ) (ν : ℂ) :
    ∃δ : ℝ,0<δ ∧ ∀r : ℂ,‖r‖<δ→
      (-r∈Complex.slitPlane→BasisFacts L ν (negativePrimitive L ν) r) ∧
      (r∈Complex.slitPlane→BasisFacts L ν (upperPrimitive L ν) r ∧
        BasisFacts L ν (lowerPrimitive L ν) r) := by
  obtain ⟨δ,hδ,hlocal⟩ := actual_local_disk L ν
  refine ⟨δ,hδ,fun r hr=>?_⟩
  rcases hlocal r hr with ⟨hs,ha,h1,hp,_⟩
  refine ⟨fun hn=>?_,fun hu=>⟨?_,?_⟩⟩
  · exact actual_basis_at L ν hs (neg_ne_zero.mp (Complex.slitPlane_ne_zero hn)) h1 ha hp
      (negative_log_hasDeriv hn)
  · exact actual_basis_at L ν hs (Complex.slitPlane_ne_zero hu) h1 ha hp
      (upper_log_hasDeriv hu)
  · exact actual_basis_at L ν hs (Complex.slitPlane_ne_zero hu) h1 ha hp
      (lower_log_hasDeriv hu)

theorem actual_upper_overlap_rows (L : ℝ) (ν : ℂ) {r : ℂ} (hi : 0<r.im) :
    basisValue L ν (negativePrimitive L ν) r=basisValue L ν (upperPrimitive L ν) r ∧
    basisFirst L ν (negativePrimitive L ν) r=basisFirst L ν (upperPrimitive L ν) r := by
  simp only [basisValue,basisFirst,primitive_upper_overlap L ν hi,and_self]

theorem actual_lower_overlap_rows (L : ℝ) (ν : ℂ) {r : ℂ} (hi : r.im<0) :
    basisValue L ν (negativePrimitive L ν) r=basisValue L ν (lowerPrimitive L ν) r ∧
    basisFirst L ν (negativePrimitive L ν) r=basisFirst L ν (lowerPrimitive L ν) r := by
  simp only [basisValue,basisFirst,primitive_lower_overlap L ν hi,and_self]

end RWZ.OriginRadialLog
