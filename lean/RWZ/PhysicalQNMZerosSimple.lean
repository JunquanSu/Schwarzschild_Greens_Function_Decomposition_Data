import RWZ.PhysicalQNMZerosFamily
import RWZ.PhysicalIncidenceDerivative

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric
open scoped Topology

/-- Differentiate a proved local identity of the actual families. -/
theorem family_derivative_at_incidence_zero
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ}
    (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈ball (-(R:ℂ)) a)
    (hb : s∈ExteriorJost.rayDampingDomain 1)
    (hz : PhysicalIncidence.Ainc .axial ell hell 1 s=0) :
    deriv (family ell hell a R) s = PhysicalIncidenceProjector.factor s *
      deriv (PhysicalIncidence.Ainc .axial ell hell 1) s := by
  have hf := (factor_analytic s).differentiableAt.hasDerivAt
  have hA := (PhysicalIncidence.Ainc_strict_analytic .axial ell hell
    (Or.inl rfl) s hb).differentiableAt.hasDerivAt
  have hd := (hf.mul hA).congr_of_eventuallyEq
    (family_eq_factor_incidence_eventually ell hell ha hR hs hb)
  simpa only [hz,mul_zero,zero_add] using hd.deriv

/-- Actual simple hatted zeros are actual simple incidence and source-W
zeros. Every normalization is explicit; no model zero appears here. -/
theorem simple_zero_transfer
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ}
    (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈ball (-(R:ℂ)) a)
    (hb : s∈ExteriorJost.rayDampingDomain 1)
    (hfactor : PhysicalIncidenceProjector.factor s≠0)
    (hz : family ell hell a R s=0)
    (hd : deriv (family ell hell a R) s≠0) :
    PhysicalIncidence.Ainc .axial ell hell 1 s=0 ∧
      deriv (PhysicalIncidence.Ainc .axial ell hell 1) s≠0 ∧
      ContinuedUP.fullW .axial ell hell 1 s=0 ∧
      deriv (ContinuedUP.fullW .axial ell hell 1) s≠0 ∧
      deriv (family ell hell a R) s = PhysicalIncidenceProjector.factor s *
        deriv (PhysicalIncidence.Ainc .axial ell hell 1) s ∧
      deriv (ContinuedUP.fullW .axial ell hell 1) s = (-2*s)*
        deriv (PhysicalIncidence.Ainc .axial ell hell 1) s := by
  have he := (family_eq_factor_incidence_eventually ell hell ha hR hs hb).eq_of_nhds
  have hA : PhysicalIncidence.Ainc .axial ell hell 1 s=0 := by
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left hfactor
  have hder := family_derivative_at_incidence_zero ell hell ha hR hs hb hA
  have hAs : deriv (PhysicalIncidence.Ainc .axial ell hell 1) s≠0 := by
    intro h
    exact hd (by rw [hder,h,mul_zero])
  have hs0 := ((ContinuedUP.strict_subset_closed 1) hb).2
  have hW := (PhysicalIncidence.Ainc_zero_iff_fullW_zero .axial ell hell 1 hs0).mp hA
  have hquot := PhysicalIncidence.Ainc_derivative .axial ell hell (Or.inl rfl) hb
  rw [hW,zero_div,add_zero] at hquot
  have hscale : (-2:ℂ)*s≠0 := mul_ne_zero (by norm_num) hs0
  have hWd : deriv (ContinuedUP.fullW .axial ell hell 1) s =
      (-2*s)*deriv (PhysicalIncidence.Ainc .axial ell hell 1) s := by
    rw [hquot]
    field_simp
  refine ⟨hA,hAs,hW,?_,hder,hWd⟩
  rw [hWd]
  exact mul_ne_zero hscale hAs

end RWZ.PhysicalQNMZeros
