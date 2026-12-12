import RWZ.RegularizedIncidenceQuadrantDefinition

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric ExteriorJost PhysicalIncidenceProjector
open scoped Topology

/-- Any actual full-disk hatA chart supplies the literal one-sided germ,
at its resonant and nonresonant points alike. -/
theorem valueS_eq_hatA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) {s : ℂ}
    (hs : s ∈ ball (-(R:ℂ)) a) (hd : s.im ≤ 0) :
    valueS p ell hell s=hatA p ell hell a R 1 s := by
  have hd' : 0 ≤ (damping s 1).re := by rw [damping_plus]; linarith
  haveI := strict_boundary_filter_neBot (Or.inl rfl) hd'
  have hc := (hatA_analytic_disk p ell hell ha hR (Or.inl rfl) s
    (ball_subset_closedBall hs)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=rayDampingDomain 1))
  have he : rawS p ell hell =ᶠ[𝓝[rayDampingDomain 1] s] hatA p ell hell a R 1 := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs),self_mem_nhdsWithin]
      with t ht hdt
    exact (hatA_ordinary_overlap p ell hell ha hR (Or.inl rfl) (ball_subset_closedBall ht)
      (full_kernel_bank_nonresonant hdt) hdt.le).symm
  exact (hc.congr' he.symm).limUnder_eq

theorem valueS_hatA_eventually (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : threshold p ell a ≤ R) {s : ℂ}
    (hs : s ∈ ball (-(R:ℂ)) a) :
    valueS p ell hell =ᶠ[𝓝[{t : ℂ | t.im ≤ 0}] s] hatA p ell hell a R 1 := by
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs),self_mem_nhdsWithin]
    with t ht hdt
  exact valueS_eq_hatA p ell hell ha hR ht hdt

theorem valueS_continuous_closed_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im ≤ 0) (hR : threshold p ell 1 ≤ -s.re) :
    ContinuousWithinAt (valueS p ell hell) {t : ℂ | t.im ≤ 0} s := by
  by_cases hi : s.im < 0
  · exact (valueS_analytic p ell hell hi).continuousAt.continuousWithinAt
  · have hz : s.im=0 := by linarith
    have hc : s= -((-s.re:ℝ):ℂ) := by apply Complex.ext <;> simp [hz]
    have hb : s ∈ ball (-((-s.re:ℝ):ℂ)) 1 := by
      change dist s (-((-s.re:ℝ):ℂ)) < 1
      rw [←hc,dist_self]
      norm_num
    have he := valueS_hatA_eventually p ell hell (by norm_num : (0:ℝ)<1) hR hb
    have he0 := valueS_eq_hatA p ell hell (by norm_num : (0:ℝ)<1) hR hb hs
    exact ((hatA_analytic_disk p ell hell (by norm_num : (0:ℝ)<1) hR (Or.inl rfl)
      s (ball_subset_closedBall hb)).continuousAt.continuousWithinAt).congr_of_eventuallyEq he he0

end RWZ.RegularizedIncidenceQuadrant
