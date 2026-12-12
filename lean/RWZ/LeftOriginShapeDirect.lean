import RWZ.LeftOriginShapeWindow
import RWZ.LeftOriginShapePole

namespace RWZ.LeftOriginShape
open Set Filter Complex Metric HorizonOriginDirect
open scoped Topology Interval

noncomputable def directRect (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y η ε : ℝ) : ℂ :=
  rectArc (weightedDirectK p ell hell T X Y) η ε

/-- Both literal rectangular indentations, with automatic physical window,
true integrability, and the same exact pole normalization as the circles. -/
theorem actual_direct_rectangle_window (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ρ C : ℝ,0<ρ ∧ 0<C ∧ ∀η : ℝ,η=1 ∨ η= -1 → ∀ε : ℝ,0<ε → 2*ε≤ρ →
      RectIntegrable (weightedDirectK p ell hell T X Y) η ε ∧
      ‖directRect p ell hell T X Y η ε- (-(η:ℂ)*(Real.pi:ℂ)/2*sourceProduct p ell X Y)‖≤4*C*ε := by
  obtain ⟨ρ,C,hρ,hC,hc,hb⟩ := actual_regular_window p ell hell T X Y
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro η hη ε hε he
  let A : ℂ := -I/2*sourceProduct p ell X Y
  have hp := rectangle_inverse_integral hη hε
  have hr := continuous_rect_integrable hη hε he hc
  have hs := rect_integrable_add (rect_integrable_const_mul hp.1 A) hr
  have hd (k : ℂ) (hk : k≠0) : weightedDirectK p ell hell T X Y k=
      A*(1/k)+regular p ell hell T X Y k := by
    simpa only [div_eq_mul_inv,one_mul] using actual_direct_decomposition p ell hell T X Y hk
  refine ⟨rect_integrable_congr hη hε hd hs,?_⟩
  have hid : directRect p ell hell T X Y η ε=
      -(η:ℂ)*(Real.pi:ℂ)/2*sourceProduct p ell X Y+
        rectArc (regular p ell hell T X Y) η ε := by
    unfold directRect
    rw [rectArc_congr hη hε hd,rectArc_add (rect_integrable_const_mul hp.1 A) hr,
      rectArc_const_mul,hp.2]
    dsimp [A]
    ring_nf
    simp
    ring
  rw [hid,add_sub_cancel_left]
  exact rectArc_norm_le hη hε he (fun z hz _=>hb z hz)

theorem actual_direct_rectangle_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y η : ℝ) (hη : η=1 ∨ η= -1) :
    Tendsto (directRect p ell hell T X Y η) (𝓝[>] (0:ℝ))
      (𝓝 (-(η:ℂ)*(Real.pi:ℂ)/2*sourceProduct p ell X Y)) := by
  obtain ⟨ρ,C,hρ,hC,hb⟩ := actual_direct_rectangle_window p ell hell T X Y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun ε : ℝ=>4*C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=4*C)).mul
      (show Tendsto (fun ε : ℝ=>ε) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  apply squeeze_zero' (Eventually.of_forall (fun ε=>norm_nonneg _)) _ hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show 0<ρ/2 by positivity))] with ε hε he
  exact (hb η hη ε hε (by linarith)).2

/-- This is a shape comparison at one and the same epsilon, not a second
origin convention. Both paths run from -epsilon to +epsilon. -/
theorem actual_direct_rectangle_circle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (upper : Bool) :
    Tendsto (fun ε : ℝ=>directRect p ell hell T X Y (if upper then 1 else -1) ε-
      originArcLeft p ell hell upper T X Y ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  cases upper
  · have hr := actual_direct_rectangle_limit p ell hell T X Y (-1) (Or.inr rfl)
    have hc := (actual_origin_half_arc p ell hell false T X Y).2
    convert hr.sub hc using 1 <;> simp <;> ring
  · have hr := actual_direct_rectangle_limit p ell hell T X Y 1 (Or.inl rfl)
    have hc := (actual_origin_half_arc p ell hell true T X Y).2
    convert hr.sub hc using 1 <;> simp <;> ring

end RWZ.LeftOriginShape
