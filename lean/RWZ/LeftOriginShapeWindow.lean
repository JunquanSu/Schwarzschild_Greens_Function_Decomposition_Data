import RWZ.LeftOriginShapeBounds

namespace RWZ.LeftOriginShape
open Set Filter Complex Metric HorizonOriginDirect
open scoped Topology

noncomputable def regular (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) : ℂ→ℂ :=
  dslope (numeratorK p ell hell T X Y) 0

/-- The filled regular remainder is defined by the actual analytic numerator.
Its radius and bound are outputs, for every finite source and observer. -/
theorem actual_regular_window (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ρ C : ℝ,0<ρ ∧ 0<C ∧ ContinuousOn (regular p ell hell T X Y) (closedBall 0 ρ) ∧
      ∀z∈closedBall (0:ℂ) ρ,‖regular p ell hell T X Y z‖≤C := by
  let A := numeratorK p ell hell T X Y
  have ha : AnalyticAt ℂ A 0 := actual_numerator_analytic p ell hell T X Y
  obtain ⟨δ,hδ,han⟩ := ha.exists_ball_analyticOnNhd
  have hc : ContinuousOn (dslope A 0) (ball 0 δ) :=
    (continuousOn_dslope (ball_mem_nhds 0 hδ)).mpr ⟨han.continuousOn,ha.differentiableAt⟩
  have hc0 : ContinuousAt (dslope A 0) 0 := continuousAt_dslope_same.mpr ha.differentiableAt
  have he : ∀ᶠz in 𝓝 (0:ℂ),‖dslope A 0 z‖<‖dslope A 0 0‖+1 :=
    hc0.norm.tendsto.eventually (eventually_lt_nhds (by linarith : ‖dslope A 0 0‖<‖dslope A 0 0‖+1))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  let ρ := min δ r/2
  have hρ : 0<ρ := div_pos (lt_min hδ hr) (by norm_num)
  have hsub (z : ℂ) (hz : z∈closedBall (0:ℂ) ρ) : z∈ball (0:ℂ) δ ∧ z∈ball (0:ℂ) r := by
    have hd : dist z 0≤ρ := hz
    have hp : min δ r<2*min δ r := by linarith [lt_min hδ hr]
    have hmin : ρ<min δ r := by dsimp [ρ];linarith
    exact ⟨lt_of_le_of_lt hd (hmin.trans_le (min_le_left _ _)),
      lt_of_le_of_lt hd (hmin.trans_le (min_le_right _ _))⟩
  refine ⟨ρ,‖dslope A 0 0‖+1,hρ,by positivity,?_,?_⟩
  · exact hc.mono (fun z hz=>(hsub z hz).1)
  · intro z hz
    exact (hs (hsub z hz).2).le

theorem actual_direct_decomposition (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hk : k≠0) :
    weightedDirectK p ell hell T X Y k=
      (-I/2*sourceProduct p ell X Y)/k+regular p ell hell T X Y k := by
  have ha := actual_numerator_identity p ell hell T X Y hk
  have hb := sub_smul_dslope (numeratorK p ell hell T X Y) 0 k
  rw [sub_zero,smul_eq_mul,actual_numerator_at_zero] at hb
  change k*regular p ell hell T X Y k=_ at hb
  field_simp [hk]
  linear_combination -2*ha-2*hb

end RWZ.LeftOriginShape
