import RWZ.HorizonExteriorBridgeSeries

/-! Actual initial state and actual real canonical identification. The
initial data are constructed by the frozen horizon family, not supplied. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def horizonExteriorBridgeState (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s X : ℂ) : RadialState :=
  horizonExteriorBridgePropagator p ell s X (canonicalHorizonState (horizonArcExpansion p ell hell) s 0)

theorem horizon_exterior_bridge_state_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    AnalyticOnNhd ℂ (horizonExteriorBridgeState p ell hell s) horizonExteriorStateStrip := by
  apply DifferentiableOn.analyticOnNhd _ horizon_exterior_state_strip_open
  intro X hX
  exact ((horizon_exterior_bridge_propagator_analytic p ell hell s X hX).differentiableAt.clm_apply
    (differentiableAt_const _)).differentiableWithinAt

theorem horizon_exterior_bridge_canonical_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (x : ℝ) :
    HasDerivAt (canonicalHorizonState (horizonArcExpansion p ell hell) s)
      ((canonicalHorizonState (horizonArcExpansion p ell hell) s x).2,
       (s^2+(physicalPotential p ell x:ℂ))*(canonicalHorizonState (horizonArcExpansion p ell hell) s x).1) x := by
  have hd := physical_radial_propagator_derivative (horizonArcExpansion p ell hell).continuous s
    (horizonExpansionAnchor (horizonArcExpansion p ell hell)) x
    (physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s
      (horizonExpansionAnchor (horizonArcExpansion p ell hell)),
     physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w s
      (horizonExpansionAnchor (horizonArcExpansion p ell hell)))
  unfold canonicalHorizonState continuedHorizonState
  simpa only [horizon_state_bounds_expansion_potential] using hd

theorem horizon_exterior_bridge_real_path_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (x : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun u : ℝ => canonicalHorizonState (horizonArcExpansion p ell hell) s (x*u))
      (horizonExteriorBridgeGenerator p ell s (x:ℂ) t
        (canonicalHorizonState (horizonArcExpansion p ell hell) s (x*t))) t := by
  have hd := (horizon_exterior_bridge_canonical_derivative p ell hell s (x*t)).scomp t
    ((hasDerivAt_id t).const_mul x)
  have hp : (horizonExteriorBridgeClip t:ℂ)*(x:ℂ)=((x*t:ℝ):ℂ) := by
    rw [horizon_exterior_bridge_clip_eq ht]
    push_cast
    ring
  rw [horizon_exterior_bridge_generator_apply,hp,horizon_exterior_bridge_q_real p ell hell] 
  simpa only [Prod.smul_mk,Complex.real_smul,smul_eq_mul,mul_assoc,mul_one,Function.comp_def] using hd

theorem horizon_exterior_bridge_state_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (x : ℝ) :
    horizonExteriorBridgeState p ell hell s (x:ℂ)=canonicalHorizonState (horizonArcExpansion p ell hell) s x := by
  have hX : (x:ℂ)∈horizonExteriorStateStrip := horizon_exterior_bridge_strip_zero
  have hA := horizon_exterior_bridge_generator_continuous p ell hell (s:=s) hX
  let A := horizonExteriorBridgeGenerator p ell s (x:ℂ)
  let v0 := canonicalHorizonState (horizonArcExpansion p ell hell) s 0
  let f := fun t : ℝ => propagationSeries A t v0
  let g := fun t : ℝ => canonicalHorizonState (horizonArcExpansion p ell hell) s (x*t)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image hA.norm.continuousOn
  let K : NNReal := ⟨max 0 B,le_max_left _ _⟩
  have hv (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : LipschitzOnWith K (fun v => A t v) Set.univ := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro v _ w _
    rw [←map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hB ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩).trans (le_max_right 0 B)) (norm_nonneg _))
  have hf (t : ℝ) : HasDerivAt f (A t (f t)) t := propagation_action_derivative hA v0 t
  have hg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (A t (g t)) t :=
    horizon_exterior_bridge_real_path_derivative p ell hell s x ht
  have heq := ODE_solution_unique_of_mem_Icc_right hv
    (HasDerivAt.continuousOn (fun t _ => hf t))
    (fun t _ => (hf t).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (HasDerivAt.continuousOn hg)
    (fun t ht => (hg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (show f 0=g 0 by simp [f,g,v0,propagation_series_initial])
  have hh := heq (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  simpa only [f,g,horizonExteriorBridgeState,horizonExteriorBridgePropagator,mul_one] using hh

end RWZ
