import RWZ.QNMParityTransferStateAlgebra

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def zMode (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  stateMap ell X s (QNMResidueAllPositions.mode ell hell R s X)
noncomputable def poleState (p : Parity) (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X : ℝ) : RadialState :=
  Complex.exp (sPole ell hell n*((|X|:ℝ):ℂ)) •
    (ContinuedUP.value p ell 1 (sPole ell hell n) X,ContinuedUP.first p ell 1 (sPole ell hell n) X/sPole ell hell n)

/-- Whole fixed-disk, actual transformed normalized state, O(1/R) parity
error in BOTH rows. This uses actual finite-interval slope control. -/
theorem actual_state_disk_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ} (ha : 0<a) (hX : X≠0) :
    ∃R0 C M : ℝ,0<R0 ∧ 0<C ∧ 0<M ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖QNMResidueAllPositions.mode ell hell R s X‖≤M ∧
      ‖zMode ell hell R s X-spatialSign X • QNMResidueAllPositions.mode ell hell R s X‖≤C/R := by
  obtain ⟨Rs,CS,M,hRs,hCS,hM,hS⟩ := actual_mode_sharp_ready ell hell ha hX
  let C := 2*mapConstant ell X*M+CS
  have hK : 0<mapConstant ell X := by unfold mapConstant; positivity
  refine ⟨max Rs (max (8*(a+1)) (4*‖gamma ell‖+2)),C,M,
    lt_of_lt_of_le hRs (le_max_left _ _),by dsimp [C]; positivity,hM,?_⟩
  intro R hR s hs
  have hrs := (le_max_left _ _).trans hR
  have hrg : 8*(a+1)≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hrG : 4*‖gamma ell‖+2≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hrp : 0<R := by linarith
  have hro : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith
  have hnR := (horizon_critical_outer_leg_disk ha.le hro hs).2.1
  have hsn : 1≤‖s‖ := by linarith [norm_nonneg (gamma ell)]
  have hg : 2*‖gamma ell‖≤‖s‖ := by linarith
  obtain ⟨hv,hd⟩ := hS R hrs s hs
  refine ⟨hv,?_⟩
  have he := state_map_free_error ell X hsn hg (QNMResidueAllPositions.mode ell hell R s X)
  have hfirst : ‖zMode ell hell R s X-
      (-(QNMResidueAllPositions.mode ell hell R s X).2,-(QNMResidueAllPositions.mode ell hell R s X).1)‖≤
      2*mapConstant ell X*M/R := by
    apply he.trans
    calc
      _ ≤ mapConstant ell X*M/‖s‖ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv hK.le) (norm_nonneg _)
      _ ≤ mapConstant ell X*M/(R/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hnR
      _ = _ := by ring
  calc
    _ ≤ ‖zMode ell hell R s X-
      (-(QNMResidueAllPositions.mode ell hell R s X).2,-(QNMResidueAllPositions.mode ell hell R s X).1)‖+
      ‖(-(QNMResidueAllPositions.mode ell hell R s X).2,-(QNMResidueAllPositions.mode ell hell R s X).1)-
        spatialSign X • QNMResidueAllPositions.mode ell hell R s X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*mapConstant ell X*M/R+CS/R := by
      rw [slope_reflection_norm]
      exact add_le_add hfirst hd
    _ = C/R := by dsimp [C]; ring

/-- This transformed family is the ACTUAL polar UP at the actual pole;
it is not labeled as outgoing at ordinary nonzero-incidence frequencies. -/
theorem zmode_root_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (hB : hatB ell hell (realCenter n) (sPole ell hell n)≠0) (X : ℝ) :
    zMode ell hell (realCenter n) (sPole ell hell n) X=poleState .polar ell hell n X := by
  unfold zMode
  rw [QNMResidueAllPositions.selected_mode_dictionary ell hell n hf hB X,state_map_smul,
    ←actual_up_state_map ell hell (Or.inl rfl) (center_disk_plus_bank n _ hf.mem_disk).2.2.1 X]
  rfl

/-- Actual RW and Z globally continued UP, same selected sPole, BOTH
rows, automatic cutoff: the sharp parity difference is O(1/R_n). -/
theorem actual_root_state_parity (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C M : ℝ,0<C ∧ 0<M ∧ ∀n : ℕ,N0≤n →
      ‖poleState .axial ell hell n X‖≤M ∧
      ‖poleState .polar ell hell n X-spatialSign X • poleState .axial ell hell n X‖≤C/realCenter n := by
  obtain ⟨Rs,CS,M,_hRs,hCS,hM,hS⟩ := actual_state_disk_ready ell hell width_pos hX
  obtain ⟨Rb,_hRb,hB⟩ := QNMResidueAllPositions.actual_hatB_safe ell hell width_pos
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell (max Rs Rb) 1
  refine ⟨max Nr Nc,CS,M,hCS,hM,?_⟩
  intro n hn
  have hf := hroot n ((le_max_left _ _).trans hn)
  have hRc := (hcut n ((le_max_right _ _).trans hn)).1
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using center_disk_contained n _ hf.mem_disk
  have hb := ((hB (realCenter n) ((le_max_right _ _).trans hRc)).2 _ hs).2.1
  have hh := hS (realCenter n) ((le_max_left _ _).trans hRc) _ hs
  rw [zmode_root_dictionary ell hell n hf hb X,
    QNMResidueAllPositions.selected_mode_dictionary ell hell n hf hb X] at hh
  exact hh

end RWZ.QNMParityTransfer
