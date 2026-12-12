import RWZ.SpectralContourRefinementRightMixedHalfAnnulus

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

noncomputable def piaCut (p : Parity) (ell : ℕ) (T X Y ε R : ℝ) : ℂ :=
  ∫ ν in ε..R,RightJost.piaCutDensity p ell ν X Y T
noncomputable def niaCut (p : Parity) (ell : ℕ) (T X Y ε R : ℝ) : ℂ :=
  ∫ ν in ε..R,RightJost.niaDirectCutDensity p ell ν X Y T

/-- Literal k=i*y dictionary, retaining the real/complex cast and Fourier
weight. It is an identity of the SAME actual direct family for every y. -/
theorem direct_axis (p : Parity) (ell : ℕ) (σ T X Y y : ℝ) :
    RightJost.directFrequencyIntegrand p ell σ T X Y (point σ 0 y)=
      Complex.exp ((y:ℂ)*(T:ℂ))*RightJost.directSplit p ell σ (y:ℂ) X Y := by
  have he : -I*point σ 0 y=(y:ℂ) := by
    simp only [point,mul_zero,Complex.ofReal_zero,zero_add]
    ring_nf
    simp
  simp only [RightJost.directFrequencyIntegrand,he]

theorem pia_axis_jump (p : Parity) (ell : ℕ) (T X Y ν : ℝ) :
    RightJost.directFrequencyIntegrand p ell 1 T X Y (point 1 0 ν)-
      RightJost.directFrequencyIntegrand p ell (-1) T X Y (point (-1) 0 ν)=
        RightJost.piaCutDensity p ell ν X Y T := by
  rw [direct_axis,direct_axis]
  unfold RightJost.piaCutDensity
  ring

theorem nia_axis_jump (p : Parity) (ell : ℕ) (T X Y ν : ℝ) :
    RightJost.directFrequencyIntegrand p ell 1 T X Y (point 1 0 (-ν))-
      RightJost.directFrequencyIntegrand p ell (-1) T X Y (point (-1) 0 (-ν))=
        RightJost.niaDirectCutDensity p ell ν X Y T := by
  rw [direct_axis,direct_axis]
  unfold RightJost.niaDirectCutDensity
  push_cast
  ring

theorem upper_axis_jump (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y ν : ℝ) :
    upperReflected p ell hell 1 T X Y (point 1 0 ν)-
      upperReflected p ell hell (-1) T X Y (point (-1) 0 ν)=
        -RightJost.piaCutDensity p ell ν X Y T := by
  have hp := pia_axis_jump p ell T X Y ν
  dsimp only [upperReflected]
  have he : point (-1) 0 ν=point 1 0 ν := by simp [point]
  rw [he] at hp ⊢
  linear_combination -hp

/-- Closed-bank source continuity proves actual ordinary finite-cut L1.
No full-NIA or origin-integrability premise is borrowed here. -/
theorem actual_cuts_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ε R : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    IntervalIntegrable (fun ν=>RightJost.piaCutDensity p ell ν X Y T) volume ε R ∧
    IntervalIntegrable (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) volume ε R := by
  have hsub : Icc ε R⊆Ioi (0:ℝ) := fun ν hν=>hε.trans_le hν.1
  exact ⟨((RightJost.pia_density_continuous p ell hell hX hY T).mono hsub).intervalIntegrable_of_Icc hεR.le,
    ((RightJost.nia_direct_density_continuous p ell hell hX hY T).mono hsub).intervalIntegrable_of_Icc hεR.le⟩

theorem actual_upper_axis_integral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ε R : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    vEdge (upperReflected p ell hell 1 T X Y) 1 0 ε R-
      vEdge (upperReflected p ell hell (-1) T X Y) (-1) 0 ε R= -piaCut p ell T X Y ε R := by
  have hp := ((actual_upper_half_annulus p ell hell (Or.inl rfl) hX hY T hε hεR).1).2.2.2.2.2
  have hm := ((actual_upper_half_annulus p ell hell (Or.inr rfl) hX hY T hε hεR).1).2.2.2.2.2
  unfold vEdge piaCut
  rw [←intervalIntegral.integral_sub hp hm,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro ν _
  exact upper_axis_jump p ell hell T X Y ν

theorem actual_lower_axis_integral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ε R : ℝ} (hX : 0<X) (hY : 0<Y) (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    vEdge (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 0 (-R) (-ε)-
      vEdge (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) 0 (-R) (-ε)=niaCut p ell T X Y ε R := by
  have hp := ((actual_lower_half_annulus p ell hell (Or.inl rfl) hX hY T hε hεR).1).2.2.2.2.2
  have hm := ((actual_lower_half_annulus p ell hell (Or.inr rfl) hX hY T hε hεR).1).2.2.2.2.2
  let f := fun y : ℝ=>RightJost.directFrequencyIntegrand p ell 1 T X Y (point 1 0 y)-
    RightJost.directFrequencyIntegrand p ell (-1) T X Y (point (-1) 0 y)
  have hn := intervalIntegral.integral_comp_neg (f:=f) (a:=ε) (b:=R)
  unfold vEdge niaCut
  rw [←intervalIntegral.integral_sub hp hm]
  change (∫ y in -R..-ε,f y)=_
  rw [←hn]
  apply intervalIntegral.integral_congr
  intro ν _
  exact nia_axis_jump p ell T X Y ν

end RWZ.SpectralContourRefinement.RightMixed
