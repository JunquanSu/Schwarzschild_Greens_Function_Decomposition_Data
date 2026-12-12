import RWZ.SpectralContourRefinementRightOriginShapePrimitive

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Consumed branch FTC including boundary endpoints; true continuity
there was constructed before using an interior derivative. -/
theorem path_FTC {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter σ η ε)) (ha : AnalyticOnNhd ℂ f (openQuarter σ η))
    (γ γ' : ℝ→ℂ) (hγ : Continuous γ) (hγ' : Continuous γ')
    (hd : ∀ t,HasDerivAt γ (γ' t) t) {a b : ℝ} (hab : a≤b)
    (hm : ∀ t∈Icc a b,γ t∈closedQuarter σ η ε)
    (hi : ∀ t∈Ioo a b,γ t∈openQuarter σ η) :
    IntervalIntegrable (fun t=>γ' t*f (γ t)) volume a b ∧
    (∫t in a..b,γ' t*f (γ t))=primitive f σ η ε (γ b)-primitive f σ η ε (γ a) := by
  have hcf := hc.comp hγ.continuousOn hm
  have hI : IntervalIntegrable (fun t=>γ' t*f (γ t)) volume a b :=
    (hγ'.continuousOn.mul hcf).intervalIntegrable_of_Icc hab
  refine ⟨hI,?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((primitive_continuous_closed hσ hη hε hc).comp hγ.continuousOn hm) _ hI
  intro t ht
  simpa only [smul_eq_mul] using
    (primitive_hasDeriv hσ hη hε ha (hi t ht)).scomp t (hd t)

noncomputable def quarterIntegral (f : ℂ→ℂ) (σ η ε : ℝ) : ℂ :=
  ∫θ in (0:ℝ)..Real.pi/2,tangent σ η ε θ*f (curve σ η ε θ)

theorem quarter_FTC {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter σ η ε)) (ha : AnalyticOnNhd ℂ f (openQuarter σ η)) :
    IntervalIntegrable (fun θ=>tangent σ η ε θ*f (curve σ η ε θ)) volume 0 (Real.pi/2) ∧
    quarterIntegral f σ η ε=
      primitive f σ η ε (point σ 0 (η*ε))-primitive f σ η ε (point σ ε 0) := by
  have h:=path_FTC hσ hη hε hc ha (curve σ η ε) (tangent σ η ε)
    (by unfold curve point;fun_prop) (by unfold tangent;fun_prop) (curve_derivative σ η ε)
    (by positivity : (0:ℝ)≤Real.pi/2) (fun _ ht=>curve_closed hσ hη hε ht)
      (fun _ ht=>curve_open hσ hη hε ht)
  refine ⟨h.1,?_⟩
  simpa [quarterIntegral,curve] using h.2

theorem top_closed {σ η ε x : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hx : x∈Icc 0 ε) : point σ x (η*ε)∈closedQuarter σ η ε := by
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;>
    simp [point,closedQuarter] <;> exact ⟨hx.1,hx.2,hε.le,by linarith [hx.1]⟩

theorem side_closed {σ η ε x : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hx : x∈Icc 0 ε) : point σ ε (η*x)∈closedQuarter σ η ε := by
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;>
    simp [point,closedQuarter] <;> exact ⟨hε.le,hx.1,hx.2,by linarith [hx.1]⟩

theorem top_open {σ η ε x : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hx : x∈Ioo 0 ε) : point σ x (η*ε)∈openQuarter σ η := by
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;> simpa [point,openQuarter] using And.intro hx.1 hε

theorem side_open {σ η ε x : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hx : x∈Ioo 0 ε) : point σ ε (η*x)∈openQuarter σ η := by
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;> simpa [point,openQuarter] using And.intro hε hx.1

/-- Literal top edge with its sigma tangent and the SAME branch
primitive. The vertical edge below is separately oriented by eta. -/
theorem top_FTC {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter σ η ε)) (ha : AnalyticOnNhd ℂ f (openQuarter σ η)) :
    (σ:ℂ)*hEdge f σ 0 ε (η*ε)=
      primitive f σ η ε (point σ ε (η*ε))-primitive f σ η ε (point σ 0 (η*ε)) := by
  have h:=path_FTC hσ hη hε hc ha (fun x=>point σ x (η*ε)) (fun _=>(σ:ℂ))
    (by unfold point;fun_prop) continuous_const (fun x=>point_horizontal_derivative σ (η*ε) x)
      hε.le (fun _ hx=>top_closed hσ hη hε hx) (fun _ hx=>top_open hσ hη hε hx)
  simpa only [hEdge,intervalIntegral.integral_const_mul] using h.2

theorem side_derivative (σ η ε t : ℝ) :
    HasDerivAt (fun u : ℝ=>point σ ε (η*u)) ((η:ℂ)*I) t := by
  have h := (point_vertical_derivative σ ε (η*t)).scomp t ((hasDerivAt_id t).const_mul η)
  simpa only [Function.comp_def,id_eq,Complex.real_smul,mul_comm,mul_one] using h

theorem side_FTC {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter σ η ε)) (ha : AnalyticOnNhd ℂ f (openQuarter σ η)) :
    ((η:ℂ)*I)*(∫u in (0:ℝ)..ε,f (point σ ε (η*u)))=
      primitive f σ η ε (point σ ε (η*ε))-primitive f σ η ε (point σ ε 0) := by
  have h:=path_FTC hσ hη hε hc ha (fun x=>point σ ε (η*x)) (fun _=>(η:ℂ)*I)
    (by unfold point;fun_prop) continuous_const (side_derivative σ η ε)
      hε.le (fun _ hx=>side_closed hσ hη hε hx) (fun _ hx=>side_open hσ hη hε hx)
  simpa only [mul_zero,intervalIntegral.integral_const_mul] using h.2

/-- Exact branch quarter-circle versus its L-shaped rectangular path.
Every endpoint, tangent, sigma and eta sign is retained. -/
theorem quarter_rectangle {f : ℂ→ℂ} {σ η ε : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hc : ContinuousOn f (closedQuarter σ η ε)) (ha : AnalyticOnNhd ℂ f (openQuarter σ η)) :
    -(σ:ℂ)*quarterIntegral f σ η ε=hEdge f σ 0 ε (η*ε)-
      ((σ:ℂ)*(η:ℂ)*I)*(∫u in (0:ℝ)..ε,f (point σ ε (η*u))) := by
  have hq:=(quarter_FTC hσ hη hε hc ha).2
  have ht:=top_FTC hσ hη hε hc ha
  have hv:=side_FTC hσ hη hε hc ha
  rcases hσ with rfl|rfl <;> norm_num only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,one_mul] at *
  · linear_combination -hq-ht+hv
  · linear_combination hq+ht-hv

end RWZ.SpectralContourRefinement.RightOriginShape
