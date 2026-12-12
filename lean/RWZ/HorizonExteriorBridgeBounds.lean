import RWZ.HorizonExteriorBridgeGeometry

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_bridge_generator_joint_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) : ContinuousOn (fun z : ℂ × ℝ => horizonExteriorBridgeGenerator p ell s z.1 z.2)
      (horizonExteriorStateStrip ×ˢ (Set.univ : Set ℝ)) := by
  have hc : Continuous (fun z : ℂ × ℝ => (horizonExteriorBridgeClip z.2:ℂ)*z.1) :=
    (Complex.continuous_ofReal.comp (horizon_exterior_bridge_clip_continuous.comp continuous_snd)).mul continuous_fst
  have hmap : MapsTo (fun z : ℂ × ℝ => (horizonExteriorBridgeClip z.2:ℂ)*z.1)
      (horizonExteriorStateStrip ×ˢ (Set.univ : Set ℝ)) horizonExteriorStateStrip :=
    fun z hz => horizon_exterior_bridge_path_mem hz.1 z.2
  have hq : ContinuousOn (fun z : ℂ × ℝ => horizonExteriorStateQ p ell
      ((horizonExteriorBridgeClip z.2:ℂ)*z.1)) (horizonExteriorStateStrip ×ˢ (Set.univ : Set ℝ)) :=
    (horizon_exterior_state_q_analytic p ell hell).continuousOn.comp hc.continuousOn hmap
  unfold horizonExteriorBridgeGenerator
  fun_prop

theorem horizon_exterior_bridge_generator_uniform_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) {w : ℂ} {r : ℝ} (hball : closedBall w r⊆horizonExteriorStateStrip) :
    ∃ K : ℝ, 0≤K ∧ ∀ X∈closedBall w r, ∀ t : ℝ,
      ‖horizonExteriorBridgeGenerator p ell s X t‖≤K := by
  have hc := (horizon_exterior_bridge_generator_joint_continuous p ell hell s).mono
    (show closedBall w r ×ˢ Icc (0:ℝ) 1⊆horizonExteriorStateStrip ×ˢ Set.univ from
      fun z hz => ⟨hball hz.1,Set.mem_univ _⟩)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (x:=w) (r:=r) |>.prod isCompact_Icc).bddAbove_image hc.norm
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro X hX t
  have hh := (hB ⟨(X,horizonExteriorBridgeClip t),⟨hX,horizon_exterior_bridge_clip_mem t⟩,rfl⟩).trans
    (le_max_right 0 B)
  simpa only [horizonExteriorBridgeGenerator,horizon_exterior_bridge_clip_eq
    (horizon_exterior_bridge_clip_mem t)] using hh

end RWZ
