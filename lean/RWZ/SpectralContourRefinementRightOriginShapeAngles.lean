import RWZ.SpectralContourRefinementRightOriginShapePhysical

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Literal circle points, with the global angle still visible. -/
theorem circle_ur (ε θ : ℝ) : circleMap 0 ε θ=curve 1 1 ε θ := by
  apply Complex.ext <;> simp [circleMap,curve,point,Complex.exp_re,Complex.exp_im,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem circle_ul (ε θ : ℝ) : circleMap 0 ε θ=curve (-1) 1 ε (Real.pi-θ) := by
  apply Complex.ext <;> simp [circleMap,curve,point,Complex.exp_re,Complex.exp_im,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_sub,Real.sin_sub]

theorem circle_ll (ε θ : ℝ) : circleMap 0 ε θ=curve (-1) (-1) ε (θ+Real.pi) := by
  apply Complex.ext <;> simp [circleMap,curve,point,Complex.exp_re,Complex.exp_im,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_add,Real.sin_add]

theorem circle_lr (ε θ : ℝ) : circleMap 0 ε θ=curve 1 (-1) ε (-θ) := by
  apply Complex.ext <;> simp [circleMap,curve,point,Complex.exp_re,Complex.exp_im,←Complex.ofReal_cos,←Complex.ofReal_sin]

noncomputable def circleDensity (f : ℂ→ℂ) (ε θ : ℝ) : ℂ :=
  deriv (circleMap 0 ε) θ*f (circleMap 0 ε θ)

/-- The actual tangent is deriv(circleMap), not a contour label sign. -/
theorem circle_path_FTC {f : ℂ→ℂ} {σ η ε a b : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter σ η ε)) (ha : AnalyticOnNhd ℂ f (openQuarter σ η))
    (hab : a≤b) (hm : ∀θ∈Icc a b,circleMap 0 ε θ∈closedQuarter σ η ε)
    (hi : ∀θ∈Ioo a b,circleMap 0 ε θ∈openQuarter σ η) :
    IntervalIntegrable (circleDensity f ε) volume a b ∧
    (∫θ in (a)..(b),circleDensity f ε θ)=
      primitive f σ η ε (circleMap 0 ε b)-primitive f σ η ε (circleMap 0 ε a) := by
  have h:=path_FTC hσ hη hε hc ha (circleMap 0 ε) (fun θ=>circleMap 0 ε θ*I)
    (differentiable_circleMap 0 ε).continuous
    ((differentiable_circleMap 0 ε).continuous.mul continuous_const)
    (hasDerivAt_circleMap 0 ε) hab hm hi
  have he : circleDensity f ε=(fun θ=>circleMap 0 ε θ*I*f (circleMap 0 ε θ)) := by
    funext θ
    rw [circleDensity,deriv_circleMap]
  simpa only [he] using h

theorem upper_right_arc {f : ℂ→ℂ} {ε : ℝ} (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter 1 1 ε)) (ha : AnalyticOnNhd ℂ f (openQuarter 1 1)) :
    IntervalIntegrable (circleDensity f ε) volume 0 (Real.pi/2) ∧
    (∫θ in ((0:ℝ))..(Real.pi/2),circleDensity f ε θ)=quarterIntegral f 1 1 ε := by
  have h:=circle_path_FTC (Or.inl rfl) (Or.inl rfl) hε hc ha (by positivity : (0:ℝ)≤Real.pi/2)
    (fun θ hθ=>by rw [circle_ur];exact curve_closed (Or.inl rfl) (Or.inl rfl) hε hθ)
    (fun θ hθ=>by rw [circle_ur];exact curve_open (Or.inl rfl) (Or.inl rfl) hε hθ)
  refine ⟨h.1,?_⟩
  rw [(quarter_FTC (Or.inl rfl) (Or.inl rfl) hε hc ha).2]
  simpa [circleMap_pi_div_two,circleMap,point,Complex.exp_neg] using h.2

theorem upper_left_arc {f : ℂ→ℂ} {ε : ℝ} (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter (-1) 1 ε)) (ha : AnalyticOnNhd ℂ f (openQuarter (-1) 1)) :
    IntervalIntegrable (circleDensity f ε) volume (Real.pi/2) Real.pi ∧
    (∫θ in (Real.pi/2)..(Real.pi),circleDensity f ε θ)= -quarterIntegral f (-1) 1 ε := by
  have h:=circle_path_FTC (Or.inr rfl) (Or.inl rfl) hε hc ha (by linarith [Real.pi_pos] : Real.pi/2≤Real.pi)
    (fun θ hθ=>by rw [circle_ul];apply curve_closed (Or.inr rfl) (Or.inl rfl) hε;constructor <;> linarith [hθ.1,hθ.2])
    (fun θ hθ=>by rw [circle_ul];apply curve_open (Or.inr rfl) (Or.inl rfl) hε;constructor <;> linarith [hθ.1,hθ.2])
  refine ⟨h.1,?_⟩
  rw [(quarter_FTC (Or.inr rfl) (Or.inl rfl) hε hc ha).2]
  simpa [circleMap_pi_div_two,circleMap,point,Complex.exp_neg] using h.2

theorem lower_left_arc {f : ℂ→ℂ} {ε : ℝ} (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter (-1) (-1) ε)) (ha : AnalyticOnNhd ℂ f (openQuarter (-1) (-1))) :
    IntervalIntegrable (circleDensity f ε) volume (-Real.pi) (-Real.pi/2) ∧
    (∫θ in (-Real.pi)..(-Real.pi/2),circleDensity f ε θ)=quarterIntegral f (-1) (-1) ε := by
  have h:=circle_path_FTC (Or.inr rfl) (Or.inr rfl) hε hc ha (by linarith [Real.pi_pos] : -Real.pi≤ -Real.pi/2)
    (fun θ hθ=>by rw [circle_ll];apply curve_closed (Or.inr rfl) (Or.inr rfl) hε;constructor <;> linarith [hθ.1,hθ.2])
    (fun θ hθ=>by rw [circle_ll];apply curve_open (Or.inr rfl) (Or.inr rfl) hε;constructor <;> linarith [hθ.1,hθ.2])
  refine ⟨h.1,?_⟩
  rw [(quarter_FTC (Or.inr rfl) (Or.inr rfl) hε hc ha).2]
  simpa [circleMap_neg_pi_div_two,circleMap,point,Complex.exp_neg] using h.2

theorem lower_right_arc {f : ℂ→ℂ} {ε : ℝ} (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter 1 (-1) ε)) (ha : AnalyticOnNhd ℂ f (openQuarter 1 (-1))) :
    IntervalIntegrable (circleDensity f ε) volume (-Real.pi/2) 0 ∧
    (∫θ in (-Real.pi/2)..((0:ℝ)),circleDensity f ε θ)= -quarterIntegral f 1 (-1) ε := by
  have h:=circle_path_FTC (Or.inl rfl) (Or.inr rfl) hε hc ha (by linarith [Real.pi_pos] : -Real.pi/2≤(0:ℝ))
    (fun θ hθ=>by rw [circle_lr];apply curve_closed (Or.inl rfl) (Or.inr rfl) hε;constructor <;> linarith [hθ.1,hθ.2])
    (fun θ hθ=>by rw [circle_lr];apply curve_open (Or.inl rfl) (Or.inr rfl) hε;constructor <;> linarith [hθ.1,hθ.2])
  refine ⟨h.1,?_⟩
  rw [(quarter_FTC (Or.inl rfl) (Or.inr rfl) hε hc ha).2]
  simpa [circleMap_neg_pi_div_two,circleMap,point,Complex.exp_neg] using h.2

end RWZ.SpectralContourRefinement.RightOriginShape
