import RWZ.MixedRealAxisOrigin

namespace RWZ.MixedRealAxis
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- Literal two real-frequency pieces. No assigned center value occurs. -/
noncomputable def realOutside (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε R : ℝ) : ℂ :=
  (∫x in -R..-ε,upperIntegrand p ell hell T X Y (point 1 x 0))+
  (∫x in ε..R,upperIntegrand p ell hell T X Y (point 1 x 0))

/-- Reuse the SAME actual finite connected lowering theorem. Both real
pieces are genuinely integrable, and every end and origin arc is retained. -/
theorem actual_real_outside_finite_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {c ε R : ℝ} (hc : 0<c) (hε : 0<ε) (hεR : ε<R) :
    IntervalIntegrable (fun x=>upperIntegrand p ell hell T X Y (point 1 x 0)) volume (-R) (-ε) ∧
    IntervalIntegrable (fun x=>upperIntegrand p ell hell T X Y (point 1 x 0)) volume ε R ∧
      realOutside p ell hell T X Y ε R=
        (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc R T X Y+
        (∫y in (0:ℝ)..c,I*upperIntegrand p ell hell T X Y (point 1 (-R) y))-
        (∫y in (0:ℝ)..c,I*upperIntegrand p ell hell T X Y (point 1 R y))-
        upperOriginArc p ell hell T X Y ε := by
  have h := actual_connected_bromwich_lowering p ell hell T X Y hc hε hεR
  refine ⟨h.2.2.2.1,h.2.2.2.2.2.1,?_⟩
  have he := h.2.2.2.2.2.2
  rw [actual_connected_bromwich_dictionary p ell hell T X Y c hc R] at he
  have hrev : (∫y in c..(0:ℝ),I*upperIntegrand p ell hell T X Y (point 1 R y))=
      -(∫y in (0:ℝ)..c,I*upperIntegrand p ell hell T X Y (point 1 R y)) :=
    intervalIntegral.integral_symm (f:=fun y : ℝ=>I*upperIntegrand p ell hell T X Y (point 1 R y)) 0 c
  rw [hrev] at he
  unfold loweredBromwich at he
  unfold realOutside upperOriginArc
  linear_combination -he

end RWZ.MixedRealAxis
