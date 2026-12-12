import RWZ.SpectralContourRefinementRightMixedCuts

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- The ORIGINAL actual FULL real trace, with both pieces left-to-right.
The physical inverse kernel is not replaced by a split transform. -/
noncomputable def puncturedReal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε R : ℝ) : ℂ :=
  (∫ x in -R..-ε,upperIntegrand p ell hell T X Y (point 1 x 0))+
  (∫ x in ε..R,upperIntegrand p ell hell T X Y (point 1 x 0))

/-- Every inner edge is retained at ONE epsilon. This is an explicit
rectangular indentation, not an asserted circle homotopy. -/
noncomputable def mixedOrigin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=
  originUpperBank (upperReflected p ell hell 1 T X Y) 1 ε+
  originUpperBank (upperReflected p ell hell (-1) T X Y) (-1) ε+
  originLowerBank (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 ε+
  originLowerBank (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) ε

noncomputable def mixedOuter (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y R : ℝ) : ℂ :=
  outerUpperBank (upperReflected p ell hell 1 T X Y) 1 R+
  outerUpperBank (upperReflected p ell hell (-1) T X Y) (-1) R+
  outerLowerBank (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 R+
  outerLowerBank (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) R

theorem actual_real_reconstruction (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ε R : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    realBank (upperReflected p ell hell 1 T X Y) 1 ε R+
      realBank (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 ε R+
    (realBank (upperReflected p ell hell (-1) T X Y) (-1) ε R+
      realBank (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) ε R)=
        puncturedReal p ell hell T X Y ε R := by
  have hpair (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      realBank (upperReflected p ell hell σ T X Y) σ ε R+
        realBank (RightJost.directFrequencyIntegrand p ell σ T X Y) σ ε R=
          realBank (upperIntegrand p ell hell T X Y) σ ε R := by
    have hU := (actual_upper_half_annulus p ell hell hσ hX hY T hε hεR).1.1
    have hD := (actual_lower_half_annulus p ell hell hσ hX hY T hε hεR).1.1
    unfold realBank hEdge
    rw [←intervalIntegral.integral_add hU hD]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [upperReflected]
    ring
  have hneg : realBank (upperIntegrand p ell hell T X Y) (-1) ε R=
      ∫ x in -R..-ε,upperIntegrand p ell hell T X Y (point 1 x 0) := by
    have h := intervalIntegral.integral_comp_neg
      (f:=fun x : ℝ=>upperIntegrand p ell hell T X Y (point 1 x 0)) (a:=ε) (b:=R)
    simpa only [realBank,hEdge,point,neg_one_mul,one_mul,Complex.ofReal_neg] using h
  rw [hpair 1 (Or.inl rfl),hpair (-1) (Or.inr rfl),hneg]
  unfold puncturedReal realBank hEdge
  ring

/-- Concrete actual finite RIGHT mixed identity. It keeps the same
PIA/NIA cutoff and ALL inner/outer edges. The NIA is DIRECT, never FULL.
No holomorphy/Cauchy/regularity/W/matching conclusion is a caller premise. -/
theorem actual_right_mixed_finite_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ε R : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    (∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      UpperHalfL1 (upperReflected p ell hell σ T X Y) σ ε R ∧
      LowerHalfL1 (RightJost.directFrequencyIntegrand p ell σ T X Y) σ ε R) ∧
    IntervalIntegrable (fun ν=>RightJost.piaCutDensity p ell ν X Y T) volume ε R ∧
    IntervalIntegrable (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) volume ε R ∧
    puncturedReal p ell hell T X Y ε R+mixedOrigin p ell hell T X Y ε+
      mixedOuter p ell hell T X Y R+I*(piaCut p ell T X Y ε R+niaCut p ell T X Y ε R)=0 := by
  have hUp := actual_upper_half_annulus p ell hell (Or.inl rfl) hX hY T hε hεR
  have hUm := actual_upper_half_annulus p ell hell (Or.inr rfl) hX hY T hε hεR
  have hLp := actual_lower_half_annulus p ell hell (Or.inl rfl) hX hY T hε hεR
  have hLm := actual_lower_half_annulus p ell hell (Or.inr rfl) hX hY T hε hεR
  have hU := actual_upper_axis_integral p ell hell hX hY T hε hεR
  have hL := actual_lower_axis_integral p ell hell hX hY T hε hεR
  have hReal := actual_real_reconstruction p ell hell hX hY T hε hεR
  have hI := actual_cuts_integrable p ell hell hX hY T hε hεR
  refine ⟨fun σ hσ=>⟨(actual_upper_half_annulus p ell hell hσ hX hY T hε hεR).1,
    (actual_lower_half_annulus p ell hell hσ hX hY T hε hεR).1⟩,hI.1,hI.2,?_⟩
  dsimp only [mixedOrigin,mixedOuter]
  simp only [Complex.ofReal_one,Complex.ofReal_neg] at hUp hUm hLp hLm
  linear_combination hUp.2+hUm.2+hLp.2+hLm.2-hReal+I*hU-I*hL

/-- Literal common-epsilon regularized expression, solved from ACTUAL
finite Cauchy. No separate singular-origin or cut limit is assigned. -/
noncomputable def commonFinite (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε R : ℝ) : ℂ :=
  -(mixedOrigin p ell hell T X Y ε+I*(piaCut p ell T X Y ε R+niaCut p ell T X Y ε R))/(2*(Real.pi:ℂ))

theorem actual_common_finite_reconstruction (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ε R : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    commonFinite p ell hell T X Y ε R=
      (puncturedReal p ell hell T X Y ε R+mixedOuter p ell hell T X Y R)/(2*(Real.pi:ℂ)) := by
  have h := (actual_right_mixed_finite_identity p ell hell hX hY T hε hεR).2.2.2
  unfold commonFinite
  congr 1
  linear_combination -h

end RWZ.SpectralContourRefinement.RightMixed
