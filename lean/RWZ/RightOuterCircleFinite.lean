import RWZ.RightOuterCirclePhysical

namespace RWZ.RightOuterCircle
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open SpectralContourRefinement.RightMixed SpectralContourRefinement.RightOriginShape
open scoped Topology Interval

/-- Fully CIRCULAR actual RIGHT finite identity. All four inner/outer
branch circles, both cut pieces and the original physical real trace
remain. Cauchy, field regularity and circle/rectangle equalities are
proved inputs, not caller hypotheses. -/
theorem actual_fully_circular_finite_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε R X Y : ℝ} (hε : 0<ε) (hεR : ε<R) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (fun ν=>RightJost.piaCutDensity p ell ν X Y T) volume ε R ∧
    IntervalIntegrable (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) volume ε R ∧
    puncturedReal p ell hell T X Y ε R+circularMixedOrigin p ell hell T X Y ε+
      mixedCircle p ell hell T X Y R+I*(piaCut p ell T X Y ε R+niaCut p ell T X Y ε R)=0 := by
  rw [actual_mixed_circle_rectangle p ell hell (hε.trans hεR) hX hY T]
  exact actual_right_circular_origin_finite_identity p ell hell hε hεR hX hY T

/-- Solving the SAME fully-circular actual finite Cauchy identity;
no separate singular cut or small-circle limit is assigned. -/
theorem actual_circular_finite_reconstruction (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε R X Y : ℝ} (hε : 0<ε) (hεR : ε<R) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    circularCommonFinite p ell hell T X Y ε R=
      (puncturedReal p ell hell T X Y ε R+mixedCircle p ell hell T X Y R)/(2*(Real.pi:ℂ)) := by
  have h:=(actual_fully_circular_finite_identity p ell hell hε hεR hX hY T).2.2
  unfold circularCommonFinite
  congr 1
  linear_combination -h

end RWZ.RightOuterCircle
