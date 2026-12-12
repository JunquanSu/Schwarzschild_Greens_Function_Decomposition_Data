import RWZ.SpectralContourRefinementRightOriginShapePaths

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval
open SpectralContourRefinement.RightMixed

/-- ACTUAL direct branch continuity on the derived compact quarter. -/
theorem actual_direct_closed (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ η ε X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hε : 0<ε)
    (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    ContinuousOn (RightJost.directFrequencyIntegrand p ell σ T X Y) (closedQuarter σ η ε) :=
  (RightJost.actual_direct_closed_bank_continuous p ell hell hσ hX hY T).mono
    (fun _ hz=>⟨hz.1,closedQuarter_nonzero hε hz⟩)

/-- ACTUAL open-bank holomorphy, not a caller regularity premise. -/
theorem actual_direct_open (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ η X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    AnalyticOnNhd ℂ (RightJost.directFrequencyIntegrand p ell σ T X Y) (openQuarter σ η) :=
  (RightJost.actual_direct_bank_analytic p ell hell hσ hX hY T).mono (fun _ hz=>hz.1)

/-- Full-minus-direct is the SAME coefficient-defined reflected branch
by frozen actual_upper_reflected_coefficient. Both terms are continuous
on this actual closed upper quarter, including its cut endpoint. -/
theorem actual_reflected_closed (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ ε X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hε : 0<ε)
    (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    ContinuousOn (upperReflected p ell hell σ T X Y) (closedQuarter σ 1 ε) := by
  apply ContinuousOn.sub _ (actual_direct_closed p ell hell hσ hε hX hY T)
  intro z hz
  exact (actual_upper_boundary_analytic p ell hell T X Y (by simpa only [one_mul] using hz.2.2.1)
    (closedQuarter_nonzero hε hz)).continuousAt.continuousWithinAt

theorem actual_reflected_open (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    AnalyticOnNhd ℂ (upperReflected p ell hell σ T X Y) (openQuarter σ 1) := by
  intro z hz
  have hi : 0<z.im := by simpa only [one_mul] using hz.2
  exact (actual_upper_boundary_analytic p ell hell T X Y hi.le (by intro he;rw [he] at hi;norm_num at hi)).sub
    (actual_direct_open p ell hell hσ hX hY T z hz)

/-- Literal actual upper branch quarter, with both signs derived and
true ordinary arc L1. Valid for EVERY positive radius, not just a good
sequence or a caller-safe window. -/
theorem actual_upper_quarter_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ ε X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hε : 0<ε)
    (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (fun θ=>tangent σ 1 ε θ*upperReflected p ell hell σ T X Y (curve σ 1 ε θ))
      volume 0 (Real.pi/2) ∧
    originUpperBank (upperReflected p ell hell σ T X Y) σ ε=
      -(σ:ℂ)*quarterIntegral (upperReflected p ell hell σ T X Y) σ 1 ε := by
  have hc:=actual_reflected_closed p ell hell hσ hε hX hY T
  have ha:=actual_reflected_open p ell hell hσ hX hY T
  refine ⟨(quarter_FTC hσ (Or.inl rfl) hε hc ha).1,?_⟩
  simpa only [originUpperBank,one_mul,Complex.ofReal_one,mul_one] using
    (quarter_rectangle hσ (Or.inl rfl) hε hc ha).symm

/-- Literal actual lower DIRECT quarter. Negative-y substitution is
proved; the same epsilon is not changed to another radius. -/
theorem actual_lower_quarter_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ ε X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hε : 0<ε)
    (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (fun θ=>tangent σ (-1) ε θ*RightJost.directFrequencyIntegrand p ell σ T X Y (curve σ (-1) ε θ))
      volume 0 (Real.pi/2) ∧
    originLowerBank (RightJost.directFrequencyIntegrand p ell σ T X Y) σ ε=
      -(σ:ℂ)*quarterIntegral (RightJost.directFrequencyIntegrand p ell σ T X Y) σ (-1) ε := by
  let f:=RightJost.directFrequencyIntegrand p ell σ T X Y
  have hc:=actual_direct_closed (η:= -1) p ell hell hσ hε hX hY T
  have ha:=actual_direct_open (η:= -1) p ell hell hσ hX hY T
  refine ⟨(quarter_FTC hσ (Or.inr rfl) hε hc ha).1,?_⟩
  have hq:=(quarter_rectangle hσ (Or.inr rfl) hε hc ha).symm
  have hn := intervalIntegral.integral_comp_neg (f:=fun y : ℝ=>f (point σ ε y)) (a:=0) (b:=ε)
  simp only [neg_zero] at hn
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_neg_eq_add] at hq
  simpa only [originLowerBank,f,vEdge,hn,neg_mul,sub_neg_eq_add] using hq

end RWZ.SpectralContourRefinement.RightOriginShape
