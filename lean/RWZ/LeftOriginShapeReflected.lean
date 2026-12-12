import RWZ.LeftOriginShapeDirect
import RWZ.LeftOriginShapeFull
import RWZ.LeftOriginShapeLocal
import RWZ.SpectralContourRefinementLeftContact

namespace RWZ.LeftOriginShape
open Set Filter Complex Metric HorizonOriginDirect SpectralContourCompletion
open scoped Topology Interval

/-- The existing coefficient-defined reflection, with its actual two
compatible bank traces; it is not defined as a full-minus-direct kernel. -/
noncomputable def reflectedUpperTrace (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k : ℂ) : ℂ := by
  classical
  exact if 0≤k.re then SpectralContourRefinement.LeftContact.weightedReflectedK p ell hell 1 T X Y k
    else SpectralContourRefinement.LeftContact.weightedReflectedK p ell hell (-1) T X Y k

noncomputable def reflectedUpperRect (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y ε : ℝ) : ℂ :=
  rectArc (reflectedUpperTrace p ell hell T X Y) 1 ε

theorem actual_left_trace_origin_split (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ρ : ℝ,0<ρ ∧ ∀k : ℂ,k≠0 → ‖k‖≤ρ →
      upperIntegrand p ell hell T X Y k=weightedDirectK p ell hell T X Y k+
        reflectedUpperTrace p ell hell T X Y k := by
  obtain ⟨ρ,hρ,_,hg⟩ := SpectralContourRefinement.LeftContact.actual_small_left_split p ell hell T X Y
  refine ⟨ρ,hρ,?_⟩
  intro k hk he
  by_cases hr : 0≤k.re
  · simpa only [upperIntegrand,reflectedUpperTrace,if_pos hr] using hg 1 (Or.inl rfl) k hk he (by simpa using hr)
  · simpa only [upperIntegrand,reflectedUpperTrace,if_neg hr] using hg (-1) (Or.inr rfl) k hk he (by linarith : 0≤(-1:ℝ)*k.re)

/-- One automatic radius gives genuine direct/reflected three-edge
integrability and the exact finite split on the literal UHP rectangle. -/
theorem actual_reflected_rectangle_window (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ρ : ℝ,0<ρ ∧ ∀ε : ℝ,0<ε → 2*ε≤ρ →
      RectIntegrable (weightedDirectK p ell hell T X Y) 1 ε ∧
      RectIntegrable (reflectedUpperTrace p ell hell T X Y) 1 ε ∧
      reflectedUpperRect p ell hell T X Y ε=
        fullUpperRect p ell hell T X Y ε-directRect p ell hell T X Y 1 ε := by
  obtain ⟨r₁,h₁,hg⟩ := actual_left_trace_origin_split p ell hell T X Y
  obtain ⟨r₂,C,h₂,_,hd⟩ := actual_direct_rectangle_window p ell hell T X Y
  refine ⟨min r₁ r₂,lt_min h₁ h₂,?_⟩
  intro ε hε he
  have hD := (hd 1 (Or.inl rfl) ε hε (he.trans (min_le_right _ _))).1
  have hF := actual_full_upper_rectangle_integrable p ell hell T X Y hε
  have hS := rect_integrable_add hF (rect_integrable_const_mul hD (-1))
  have hc (z : ℂ) (hz : z∈closedBall (0:ℂ) r₁) (hzn : z≠0) :
      reflectedUpperTrace p ell hell T X Y z=upperIntegrand p ell hell T X Y z+
        (-1:ℂ)*weightedDirectK p ell hell T X Y z := by
    have hs := hg z hzn (by simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hz)
    linear_combination -hs
  have hR := rect_local_congr (Or.inl rfl) hε (he.trans (min_le_left _ _)) hc hS
  refine ⟨hD,hR.1,?_⟩
  unfold reflectedUpperRect
  rw [hR.2,rectArc_add hF (rect_integrable_const_mul hD (-1)),rectArc_const_mul]
  change fullUpperRect p ell hell T X Y ε+(-1:ℂ)*directRect p ell hell T X Y 1 ε=_
  ring

theorem actual_reflected_rectangle_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (reflectedUpperRect p ell hell T X Y) (𝓝[>] (0:ℝ))
      (𝓝 ((Real.pi:ℂ)/2*sourceProduct p ell X Y)) := by
  have h := (actual_full_upper_rectangle_limit p ell hell T X Y).sub
    (actual_direct_rectangle_limit p ell hell T X Y 1 (Or.inl rfl))
  have hc : (0:ℂ)-(-(1:ℂ)*(Real.pi:ℂ)/2*sourceProduct p ell X Y)=
      (Real.pi:ℂ)/2*sourceProduct p ell X Y := by ring
  simp only [Complex.ofReal_one] at h
  rw [hc] at h
  apply h.congr'
  obtain ⟨ρ,hρ,hg⟩ := actual_reflected_rectangle_window p ell hell T X Y
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show 0<ρ/2 by positivity))] with ε hε he
  exact (hg ε hε (by linarith)).2.2.symm

end RWZ.LeftOriginShape
