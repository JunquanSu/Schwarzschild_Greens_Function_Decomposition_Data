import RWZ.SpectralContourRefinementRightOriginShapeArc

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open SpectralContourRefinement.RightMixed
open scoped Topology Interval

noncomputable def circularCommonFinite (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε R : ℝ) : ℂ :=
  -(circularMixedOrigin p ell hell T X Y ε+I*(piaCut p ell T X Y ε R+niaCut p ell T X Y ε R))/(2*(Real.pi:ℂ))

noncomputable def circularCommonInfinite (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=
  -(circularMixedOrigin p ell hell T X Y ε+I*((∫ν in Ioi ε,RightJost.piaCutDensity p ell ν X Y T)+
    (∫ν in Ioi ε,RightJost.niaDirectCutDensity p ell ν X Y T)))/(2*(Real.pi:ℂ))

/-- Actual finite RIGHT Cauchy with literal circular inner arcs and
all rectangular OUTER edges still present. This does not assert a large
circle/rectangle corner identity. -/
theorem actual_right_circular_origin_finite_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ε R X Y : ℝ} (hε : 0<ε) (hεR : ε<R) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (fun ν=>RightJost.piaCutDensity p ell ν X Y T) volume ε R ∧
    IntervalIntegrable (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) volume ε R ∧
    puncturedReal p ell hell T X Y ε R+circularMixedOrigin p ell hell T X Y ε+
      mixedOuter p ell hell T X Y R+I*(piaCut p ell T X Y ε R+niaCut p ell T X Y ε R)=0 := by
  have h:=actual_right_mixed_finite_identity p ell hell hX hY T hε hεR
  rw [actual_mixed_circle_rectangle p ell hell hε hX hY T]
  exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩

/-- Global SAME canonical inverse, with literal cU pi DOWN 0 and cL
-pi UP 0, the ACTUAL respective branches, and ONE epsilon shared by
both cuts. Only strict |X-Y|<T<X+Y; individual IR terms are not separated. -/
theorem actual_right_circular_joint_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) {T X Y : ℝ} (hX : 0<X) (hY : 0<Y)
    (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (fun q : ℕ×ℝ=>circularCommonFinite p ell hell T X Y q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  apply (actual_right_mixed_common_epsilon_inverse p ell hell c hc hX hY hd hS).congr'
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with q hq
  unfold circularCommonFinite commonFinite
  rw [actual_mixed_circle_rectangle p ell hell hq hX hY T]

/-- Actual ordinary UV integrals at each positive epsilon and then
ONE common origin limit, retaining genuine circular branch indents. -/
theorem actual_right_circular_ordinary_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) {T X Y : ℝ} (hX : 0<X) (hY : 0<Y)
    (hd : |X-Y|<T) (hS : T<X+Y) :
    (∀ ε : ℝ,0<ε →
      IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Ioi ε) ∧
      IntegrableOn (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) (Ioi ε)) ∧
    Tendsto (circularCommonInfinite p ell hell T X Y) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  have h:=actual_right_mixed_ordinary_common_epsilon_inverse p ell hell c hc hX hY hd hS
  refine ⟨h.1,h.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold circularCommonInfinite commonInfinite
  rw [actual_mixed_circle_rectangle p ell hell hε hX hY T]

/-- Final physics-only RIGHT Region-II facade: the auxiliary Bromwich
height is selected internally. Both joint finite and genuine ordinary
UV versions retain the SAME literal circular origin and ONE epsilon. -/
theorem actual_right_regionII_inverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : 0<X) (hY : 0<Y) (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (fun q : ℕ×ℝ=>circularCommonFinite p ell hell T X Y q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) ∧
    (∀ ε : ℝ,0<ε →
      IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Ioi ε) ∧
      IntegrableOn (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) (Ioi ε)) ∧
    Tendsto (circularCommonInfinite p ell hell T X Y) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) :=
  ⟨actual_right_circular_joint_inverse p ell hell 1 (by norm_num) hX hY hd hS,
    actual_right_circular_ordinary_inverse p ell hell 1 (by norm_num) hX hY hd hS⟩

end RWZ.SpectralContourRefinement.RightOriginShape
