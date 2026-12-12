import RWZ.SpectralContourCompletionPoleBoxAlgebra

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

noncomputable def leftRealOutside (f : ℂ→ℂ) (ε R : ℝ) : ℂ :=
  hEdge f 1 (-R) (-ε) 0+hEdge f 1 ε R 0
noncomputable def leftOriginLower (f : ℂ→ℂ) (ε : ℝ) : ℂ :=
  -I*vEdge f 1 (-ε) (-ε) 0+hEdge f 1 (-ε) ε (-ε)+I*vEdge f 1 ε (-ε) 0
noncomputable def leftOriginUpper (f : ℂ→ℂ) (ε : ℝ) : ℂ :=
  I*vEdge f 1 (-ε) 0 ε+hEdge f 1 (-ε) ε ε-I*vEdge f 1 ε 0 ε
noncomputable def leftOuterLower (f : ℂ→ℂ) (R : ℝ) : ℂ :=
  -I*vEdge f 1 R (-R) 0-hEdge f 1 (-R) R (-R)+I*vEdge f 1 (-R) (-R) 0
noncomputable def leftOuterUpper (f : ℂ→ℂ) (R : ℝ) : ℂ :=
  I*vEdge f 1 R 0 R-hEdge f 1 (-R) R R-I*vEdge f 1 (-R) 0 R

/-- Three actual rectangles joined before any pole/origin limit. The
inner boundary is LEFT-to-RIGHT, opposite to the hole boundary orientation. -/
theorem left_lower_notch_period (f : ℂ→ℂ) {ε R : ℝ} (hε : 0<ε) (heR : ε<R)
    (hL : RectangleIntegrable f (-R) (-ε) (-R) 0)
    (hC : RectangleIntegrable f (-ε) ε (-R) (-ε))
    (hR : RectangleIntegrable f ε R (-R) 0) :
    leftRealOutside f ε R+leftOriginLower f ε+leftOuterLower f R=
      -(rectangleBoundary f (-R) (-ε) (-R) 0+
        rectangleBoundary f (-ε) ε (-R) (-ε)+rectangleBoundary f ε R (-R) 0) := by
  have hp : 0<R := hε.trans heR
  have hH1 := intervalIntegral.integral_add_adjacent_intervals hL.1 hC.1
  have hH2 := intervalIntegral.integral_add_adjacent_intervals (hL.1.trans hC.1) hR.1
  have hH : hEdge f 1 (-R) (-ε) (-R)+hEdge f 1 (-ε) ε (-R)+hEdge f 1 ε R (-R)=hEdge f 1 (-R) R (-R) := by
    dsimp only [hEdge]
    linear_combination hH1+hH2
  have hIL : IntervalIntegrable (fun y=>f (point 1 (-ε) y)) volume (-ε) 0 :=
    hL.2.2.1.mono_set (by rw [uIcc_of_le (neg_nonpos.mpr hε.le),uIcc_of_le (neg_nonpos.mpr hp.le)];exact Icc_subset_Icc (neg_le_neg heR.le) le_rfl)
  have hIR : IntervalIntegrable (fun y=>f (point 1 ε y)) volume (-ε) 0 :=
    hR.2.2.2.mono_set (by rw [uIcc_of_le (neg_nonpos.mpr hε.le),uIcc_of_le (neg_nonpos.mpr hp.le)];exact Icc_subset_Icc (neg_le_neg heR.le) le_rfl)
  have hVL := intervalIntegral.integral_add_adjacent_intervals hC.2.2.2 hIL
  have hVR := intervalIntegral.integral_add_adjacent_intervals hC.2.2.1 hIR
  unfold leftRealOutside leftOriginLower leftOuterLower rectangleBoundary
  dsimp only [hEdge,vEdge] at hH hVL hVR ⊢
  linear_combination hH-I*hVL+I*hVR

theorem left_upper_notch_period (f : ℂ→ℂ) {ε R : ℝ} (hε : 0<ε) (heR : ε<R)
    (hL : RectangleIntegrable f (-R) (-ε) 0 R)
    (hC : RectangleIntegrable f (-ε) ε ε R)
    (hR : RectangleIntegrable f ε R 0 R) :
    leftRealOutside f ε R+leftOriginUpper f ε+leftOuterUpper f R=
      rectangleBoundary f (-R) (-ε) 0 R+
        rectangleBoundary f (-ε) ε ε R+rectangleBoundary f ε R 0 R := by
  have hp : 0<R := hε.trans heR
  have hH1 := intervalIntegral.integral_add_adjacent_intervals hL.2.1 hC.2.1
  have hH2 := intervalIntegral.integral_add_adjacent_intervals (hL.2.1.trans hC.2.1) hR.2.1
  have hH : hEdge f 1 (-R) (-ε) R+hEdge f 1 (-ε) ε R+hEdge f 1 ε R R=hEdge f 1 (-R) R R := by
    dsimp only [hEdge]
    linear_combination hH1+hH2
  have hIL : IntervalIntegrable (fun y=>f (point 1 (-ε) y)) volume 0 ε :=
    hL.2.2.1.mono_set (by rw [uIcc_of_le hε.le,uIcc_of_le hp.le];exact Icc_subset_Icc le_rfl heR.le)
  have hIR : IntervalIntegrable (fun y=>f (point 1 ε y)) volume 0 ε :=
    hR.2.2.2.mono_set (by rw [uIcc_of_le hε.le,uIcc_of_le hp.le];exact Icc_subset_Icc le_rfl heR.le)
  have hVL := intervalIntegral.integral_add_adjacent_intervals hIL hC.2.2.2
  have hVR := intervalIntegral.integral_add_adjacent_intervals hIR hC.2.2.1
  unfold leftRealOutside leftOriginUpper leftOuterUpper rectangleBoundary
  dsimp only [hEdge,vEdge] at hH hVL hVR ⊢
  linear_combination hH+I*hVL-I*hVR

end RWZ.SpectralContourCompletion
