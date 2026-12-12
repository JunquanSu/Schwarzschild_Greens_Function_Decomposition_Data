import RWZ.OriginRadialLogStates

namespace RWZ.OriginRadialLog
open Set Complex Metric
open scoped Topology

def negativeDomain (δ : ℝ) : Set ℂ := Metric.ball 0 δ ∩ {r : ℂ | -r∈Complex.slitPlane}
def slitDomain (δ : ℝ) : Set ℂ := Metric.ball 0 δ ∩ Complex.slitPlane

theorem negative_domain_open (δ : ℝ) : IsOpen (negativeDomain δ) :=
  isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)

theorem slit_domain_open (δ : ℝ) : IsOpen (slitDomain δ) :=
  isOpen_ball.inter Complex.isOpen_slitPlane

/-- Analyticity and the two ODE rows of the explicitly constructed local
second columns, without an analyticity or ODE premise for those columns. -/
theorem actual_three_branch_analytic (L : ℝ) (ν : ℂ) :
    ∃δ : ℝ,0<δ ∧
      AnalyticOnNhd ℂ (basisValue L ν (negativePrimitive L ν)) (negativeDomain δ) ∧
      AnalyticOnNhd ℂ (basisFirst L ν (negativePrimitive L ν)) (negativeDomain δ) ∧
      AnalyticOnNhd ℂ (basisValue L ν (upperPrimitive L ν)) (slitDomain δ) ∧
      AnalyticOnNhd ℂ (basisFirst L ν (upperPrimitive L ν)) (slitDomain δ) ∧
      AnalyticOnNhd ℂ (basisValue L ν (lowerPrimitive L ν)) (slitDomain δ) ∧
      AnalyticOnNhd ℂ (basisFirst L ν (lowerPrimitive L ν)) (slitDomain δ) := by
  obtain ⟨δ,hδ,hfacts⟩ := actual_three_branch_bases L ν
  have hn (r : ℂ) (hr : r∈negativeDomain δ) : BasisFacts L ν (negativePrimitive L ν) r :=
    (hfacts r (mem_ball_zero_iff.mp hr.1)).1 hr.2
  have hu (r : ℂ) (hr : r∈slitDomain δ) : BasisFacts L ν (upperPrimitive L ν) r :=
    ((hfacts r (mem_ball_zero_iff.mp hr.1)).2 hr.2).1
  have hl (r : ℂ) (hr : r∈slitDomain δ) : BasisFacts L ν (lowerPrimitive L ν) r :=
    ((hfacts r (mem_ball_zero_iff.mp hr.1)).2 hr.2).2
  exact ⟨δ,hδ,
    (show DifferentiableOn ℂ (basisValue L ν (negativePrimitive L ν)) (negativeDomain δ) from
      fun r hr=>(hn r hr).1.differentiableAt.differentiableWithinAt).analyticOnNhd (negative_domain_open δ),
    (show DifferentiableOn ℂ (basisFirst L ν (negativePrimitive L ν)) (negativeDomain δ) from
      fun r hr=>(hn r hr).2.1.differentiableAt.differentiableWithinAt).analyticOnNhd (negative_domain_open δ),
    (show DifferentiableOn ℂ (basisValue L ν (upperPrimitive L ν)) (slitDomain δ) from
      fun r hr=>(hu r hr).1.differentiableAt.differentiableWithinAt).analyticOnNhd (slit_domain_open δ),
    (show DifferentiableOn ℂ (basisFirst L ν (upperPrimitive L ν)) (slitDomain δ) from
      fun r hr=>(hu r hr).2.1.differentiableAt.differentiableWithinAt).analyticOnNhd (slit_domain_open δ),
    (show DifferentiableOn ℂ (basisValue L ν (lowerPrimitive L ν)) (slitDomain δ) from
      fun r hr=>(hl r hr).1.differentiableAt.differentiableWithinAt).analyticOnNhd (slit_domain_open δ),
    (show DifferentiableOn ℂ (basisFirst L ν (lowerPrimitive L ν)) (slitDomain δ) from
      fun r hr=>(hl r hr).2.1.differentiableAt.differentiableWithinAt).analyticOnNhd (slit_domain_open δ)⟩

end RWZ.OriginRadialLog
