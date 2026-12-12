import RWZ.SpectralContourRefinementRightOriginShapeGeometry

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- This is the actual branch FIELD integral on its own quadrant,
not a Laurent-pole primitive. -/
noncomputable def primitive (f : ℂ→ℂ) (σ η ε : ℝ) : ℂ→ℂ :=
  strengthContourPrimitive f (anchor σ η ε)

theorem primitive_hasDeriv {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hf : AnalyticOnNhd ℂ f (openQuarter σ η)) {z : ℂ} (hz : z∈openQuarter σ η) :
    HasDerivAt (primitive f σ η ε) (f z) z :=
  strength_contour_construct_primitive (openQuarter_open σ η)
    ((openQuarter_convex σ η hσ hη).starConvex (anchor_mem hσ hη hε).2)
    (fun w hw=>(hf w hw).differentiableAt.hasDerivAt) hf.deriv.continuousOn hz

/-- Endpoint continuity is derived from the TRUE continuous branch on
the compact closed quadrant, using the explicitly constructed segment
integral. It is not inferred from interior analyticity alone. -/
theorem primitive_continuous_closed {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hf : ContinuousOn f (closedQuarter σ η ε)) :
    ContinuousOn (primitive f σ η ε) (closedQuarter σ η ε) := by
  let K:=closedQuarter σ η ε
  let a:=anchor σ η ε
  let clamp : ℝ→ℝ:=fun t=>max 0 (min t 1)
  have hclamp : Continuous clamp := by unfold clamp;fun_prop
  have hcb (t : ℝ) : 0≤clamp t ∧ clamp t≤1 := by
    dsimp only [clamp]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (closedQuarter_compact (ε:=ε) hσ hη)
  have ha : a∈K := (anchor_mem hσ hη hε).1
  have hmem (p : K×ℝ) : strengthContourSegment a p.1.val (clamp p.2)∈K := by
    simpa only [strengthContourSegment,←Complex.real_smul] using
      ((closedQuarter_convex σ η ε).starConvex ha).add_smul_sub_mem p.1.property (hcb p.2).1 (hcb p.2).2
  let φ : K×ℝ→K := fun p=>⟨strengthContourSegment a p.1.val (clamp p.2),hmem p⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    dsimp only [strengthContourSegment,φ]
    fun_prop
  have hfc : Continuous (fun p : K×ℝ=>f (φ p).val) := hf.restrict.comp hφ
  have hF : Continuous (fun p : K×ℝ=>(p.1.val-a)*f (φ p).val) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const |>.mul hfc
  have hI : Continuous (fun z : K=>∫t in Icc (0:ℝ) 1,(z.val-a)*f (φ (z,t)).val) :=
    continuous_parametric_integral_of_continuous
      (f:=fun (z:K) (t:ℝ)=>(z.val-a)*f (φ (z,t)).val) (μ:=volume) hF isCompact_Icc
  rw [continuousOn_iff_continuous_restrict]
  apply hI.congr
  intro z
  dsimp only [φ,primitive,strengthContourPrimitive]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : clamp t=t := by simp only [clamp,min_eq_left ht.2,max_eq_right ht.1]
  rw [he]

end RWZ.SpectralContourRefinement.RightOriginShape
