import RWZ.SpectralContourCompletionLeftFinite
import RWZ.LeftOriginShapeMixed

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem left_origin_upper_rect (f : ℂ→ℂ) (ε : ℝ) :
    leftOriginUpper f ε=LeftOriginShape.rectArc f 1 ε := by
  have hs := intervalIntegral.integral_symm (μ:=volume) (f:=fun y=>I*f (point 1 ε y)) (a:=ε) (b:=0)
  unfold leftOriginUpper LeftOriginShape.rectArc
  simp only [one_mul]
  dsimp only [hEdge,vEdge]
  simp_rw [intervalIntegral.integral_const_mul] at hs ⊢
  linear_combination -hs

theorem left_origin_lower_rect (f : ℂ→ℂ) (ε : ℝ) :
    leftOriginLower f ε=LeftOriginShape.rectArc f (-1) ε := by
  have hs := intervalIntegral.integral_symm (μ:=volume) (f:=fun y=>I*f (point 1 (-ε) y)) (a:=0) (b:= -ε)
  unfold leftOriginLower LeftOriginShape.rectArc
  simp only [neg_one_mul]
  dsimp only [hEdge,vEdge]
  simp_rw [intervalIntegral.integral_const_mul] at hs ⊢
  linear_combination -hs

/-- Same literal rectangular path and ONE epsilon as MAIN's actual
coefficient-defined contact. The full-D extension is identified via the
derived physical finite split, not presumed to be a raw resonant value. -/
theorem actual_left_mixed_origin_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∀ᶠε : ℝ in 𝓝[>] 0,leftMixedOrigin p ell hell T X Y ε/(2*Real.pi:ℂ)=
      LeftOriginShape.rawMixedRect p ell hell T X Y ε := by
  obtain ⟨ρ,hρ,hb⟩ := LeftOriginShape.actual_reflected_rectangle_window p ell hell T X Y
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ)<ρ/2 by positivity))] with ε hε he
  have hw := hb ε hε (by linarith)
  have hF := LeftOriginShape.actual_full_upper_rectangle_integrable p ell hell T X Y hε
  have hD : leftDirectIntegrand p ell hell T X Y=HorizonOriginDirect.weightedDirectK p ell hell T X Y := rfl
  have hG : leftReflectedGerm p ell hell T X Y=
      fun z=>upperIntegrand p ell hell T X Y z+(-1:ℂ)*HorizonOriginDirect.weightedDirectK p ell hell T X Y z := by
    funext z;unfold leftReflectedGerm;rw [hD];ring
  unfold leftMixedOrigin LeftOriginShape.rawMixedRect
  rw [left_origin_upper_rect,left_origin_lower_rect,hG,hD,
    LeftOriginShape.rectArc_add hF (LeftOriginShape.rect_integrable_const_mul hw.1 (-1)),
    LeftOriginShape.rectArc_const_mul,hw.2.2]
  dsimp only [LeftOriginShape.fullUpperRect,LeftOriginShape.directRect]
  ring

theorem actual_left_mixed_origin_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    Tendsto (fun ε : ℝ=>leftMixedOrigin p ell hell T X Y ε/(2*Real.pi:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (HorizonOriginDirect.sourceProduct p ell X Y/2)) :=
  (LeftOriginShape.actual_raw_mixed_rectangle_limit p ell hell T X Y).congr'
    (Filter.EventuallyEq.symm (actual_left_mixed_origin_dictionary p ell hell T X Y))

end RWZ.SpectralContourCompletion
