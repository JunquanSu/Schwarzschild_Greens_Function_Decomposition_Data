import RWZ.NonLatticeCutPoleIncidenceBase

namespace RWZ.NonLatticeCutPole.RealRate
open Set Filter Metric Complex OriginRadialLog
open NonASStripIncidence
open scoped Topology

/-- Constant actual Cramer coordinates on a punctured negative half-disk.
The nonzero logarithmic coefficient is proved from the actual negative
radial energy exclusion, rather than imposed on the unknown solution. -/
theorem actual_negative_origin_coordinates {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) :
    ∃δ : ℝ,0<δ ∧ ∃a b : ℂ,b≠0 ∧
      ∀r∈leftDisk δ,
        Left.value L β r=
          a*originRegularPhysical L (nu β) r+b*basisValue L (nu β) (negativePrimitive L (nu β)) r ∧
        Left.first L β r=
          a*originRegularXState L (nu β) r+b*basisFirst L (nu β) (negativePrimitive L (nu β)) r := by
  obtain ⟨δ₁,hδ₁,hlocal⟩ := actual_local_disk L (nu β)
  obtain ⟨δ₂,hδ₂,hbasis⟩ := actual_three_branch_bases L (nu β)
  let δ := min δ₁ δ₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  let A := fun r : ℂ=>RWZ.wronskian (Left.value L β r)
    (Left.first L β r) (basisValue L (nu β) (negativePrimitive L (nu β)) r)
      (basisFirst L (nu β) (negativePrimitive L (nu β)) r)
  let B := fun r : ℂ=>RWZ.wronskian (originRegularPhysical L (nu β) r) (originRegularXState L (nu β) r)
    (Left.value L β r) (Left.first L β r)
  have hd (r : ℂ) (hr : r∈leftDisk δ) : HasDerivAt A 0 r ∧ HasDerivAt B 0 r := by
    have hn : ‖r‖<δ := mem_ball_zero_iff.mp hr.1
    have hl := hlocal r (lt_of_lt_of_le hn (min_le_left _ _))
    have h0 := NegativeRadialContinuation.radial_nonzero hr.2
    have hs : -r∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      change 0< -r.re
      exact neg_pos.mpr hr.2))
    have hb := (hbasis r (lt_of_lt_of_le hn (min_le_right _ _))).1 hs
    have hv := Left.value_hasDeriv hL hN hr.2
    have hf := Left.first_hasDeriv hL hN hr.2
    have hR := regular_value_hasDeriv L (nu β) hl.1 h0 hl.2.2.1
    have hRX := regular_first_hasDeriv L (nu β) hl.1 h0 hl.2.2.1
    exact ⟨determinant_hasDeriv hv hf hb.1 hb.2.1,
      determinant_hasDeriv hR hRX hv hf⟩
  obtain ⟨a,ha⟩ := (left_disk_open δ).exists_is_const_of_deriv_eq_zero
    (left_disk_convex δ).isPreconnected (fun r hr=>(hd r hr).1.differentiableAt.differentiableWithinAt)
    (fun r hr=>(hd r hr).1.deriv)
  obtain ⟨b,hb⟩ := (left_disk_open δ).exists_is_const_of_deriv_eq_zero
    (left_disk_convex δ).isPreconnected (fun r hr=>(hd r hr).2.differentiableAt.differentiableWithinAt)
    (fun r hr=>(hd r hr).2.deriv)
  have hc (r : ℂ) (hr : r∈leftDisk δ) :
      Left.value L β r=a*originRegularPhysical L (nu β) r+
        b*basisValue L (nu β) (negativePrimitive L (nu β)) r ∧
      Left.first L β r=a*originRegularXState L (nu β) r+
        b*basisFirst L (nu β) (negativePrimitive L (nu β)) r := by
    have hl := hlocal r (lt_of_lt_of_le (mem_ball_zero_iff.mp hr.1) (min_le_left _ _))
    have he := actual_cramer_rows L (nu β) (negativePrimitive L (nu β))
      (NegativeRadialContinuation.radial_nonzero hr.2) hl.2.1
      (Left.value L β r) (Left.first L β r)
    change _=A r*_+B r*_ ∧ _=A r*_+B r*_ at he
    rw [ha r hr,hb r hr] at he
    exact he
  refine ⟨δ,hδ,a,b,?_,hc⟩
  intro hb0
  apply Energy.actual_not_regular_origin hL hN
  have he : ∀ᶠr : ℝ in 𝓝[<] (0:ℝ),(r:ℂ)∈leftDisk δ := by
    have hn : ∀ᶠr : ℝ in 𝓝[<] (0:ℝ),‖(r:ℂ)‖<δ :=
      (((Complex.continuous_ofReal.tendsto 0).norm).eventually (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn,self_mem_nhdsWithin] with r hn hr
    exact ⟨mem_ball_zero_iff.mpr hn,show (r:ℂ).re<0 from hr⟩
  refine ⟨a,?_,?_⟩
  · filter_upwards [he] with r hr
    simpa only [hb0,zero_mul,add_zero,Energy.value,nu] using (hc (r:ℂ) hr).1
  · filter_upwards [he] with r hr
    simpa only [hb0,zero_mul,add_zero,Energy.first,nu] using (hc (r:ℂ) hr).2

end RWZ.NonLatticeCutPole.RealRate
