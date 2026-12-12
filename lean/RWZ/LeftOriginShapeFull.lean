import RWZ.LeftOriginShapeBounds
import RWZ.MixedRealAxisOrigin

namespace RWZ.LeftOriginShape
open Set Filter Complex Metric HorizonOriginDirect SpectralContourCompletion
open scoped Topology Interval

noncomputable def fullUpperRect (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y ε : ℝ) : ℂ :=
  rectArc (upperIntegrand p ell hell T X Y) 1 ε

theorem actual_full_upper_rectangle_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {ε : ℝ} (hε : 0<ε) :
    RectIntegrable (upperIntegrand p ell hell T X Y) 1 ε := by
  apply halfplane_continuous_rect_integrable (Or.inl rfl) hε
  intro z hz hi
  exact (actual_upper_boundary_analytic p ell hell T X Y (by simpa using hi) hz).continuousAt

theorem actual_full_upper_rectangle_window (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ρ K : ℝ,0<ρ ∧ 0<K ∧ ∀ε : ℝ,0<ε → 2*ε≤ρ →
      ‖fullUpperRect p ell hell T X Y ε‖≤4*K*ε := by
  obtain ⟨ρ,K,hρ,_,hK,hb⟩ := MixedRealAxis.actual_upper_origin_window p ell hell T X Y
  refine ⟨ρ,K,hρ,hK,?_⟩
  intro ε hε he
  exact rectArc_norm_le (Or.inl rfl) hε he (fun z hz hzn=>hb z hzn (by
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hz))

theorem actual_full_upper_rectangle_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fullUpperRect p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨ρ,K,hρ,hK,hb⟩ := actual_full_upper_rectangle_window p ell hell T X Y
  have he : ∀ᶠε : ℝ in 𝓝[>] 0,‖fullUpperRect p ell hell T X Y ε‖≤4*K*ε := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show 0<ρ/2 by positivity))] with ε hε he
    exact hb ε hε (by linarith)
  have hlim : Tendsto (fun ε : ℝ=>4*K*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=4*K)).mul
      (show Tendsto (fun ε : ℝ=>ε) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  exact squeeze_zero_norm' he hlim

end RWZ.LeftOriginShape
