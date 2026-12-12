import RWZ.PhysicalQNMPairedConjugate
import RWZ.QNMResidueAllPositions

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem actual_all_weighted_residue_bound (ell : ℕ) (hell : 2 ≤ ell) {X Y : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖QNMResidueAllPositions.normalizedResidue ell hell n X Y‖ ≤ C := by
  obtain ⟨Ng,Cg,hCg,hG⟩ := QNMResidueAllPositions.actual_residue_rate ell hell hX hY
  let F := PhysicalIncidenceN1.muBound (height+2)
  let D := 1+F
  have hF : 0 < F := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨max Ng 2,Cg+F*D*D,by positivity,?_⟩
  intro n hn
  have hng : Ng ≤ n := (le_max_left _ _).trans hn
  have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_max_right Ng 2).trans hn
  have hr1 : 1 ≤ realCenter n := by unfold realCenter; linarith
  have hsp := PhysicalIncidenceN1.rate_control hr1
  have hden : 1 ≤ realCenter n*Real.sqrt (realCenter n) :=
    one_le_mul_of_one_le_of_one_le hr1 hsp.2.1
  have hc : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖ ≤ height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      center_disk_contained n _ (mem_closedBall_self radius_pos.le)
  have hL := centerLeading_norm (PhysicalIncidenceN1.mu_norm_bounds hc).2
  have hx := (norm_fst_le (QNMResidueAllPositions.centerTarget n X)).trans
    (QNMResidueAllPositions.center_target_bound n X)
  have hy := (norm_fst_le (QNMResidueAllPositions.centerTarget n Y)).trans
    (QNMResidueAllPositions.center_target_bound n Y)
  have hl : ‖QNMResidueAllPositions.leading n X Y‖ ≤ F*D*D := by
    rw [QNMResidueAllPositions.leading,norm_mul,norm_mul,norm_neg]
    exact mul_le_mul (mul_le_mul (hL.trans (div_le_self hF.le hr1)) hx (norm_nonneg _) hF.le)
      hy (norm_nonneg _) (by positivity)
  have ht := norm_add_le
    (QNMResidueAllPositions.normalizedResidue ell hell n X Y-QNMResidueAllPositions.leading n X Y)
    (QNMResidueAllPositions.leading n X Y)
  rw [sub_add_cancel] at ht
  exact ht.trans
    ((add_le_add (hG n hng) hl).trans (add_le_add (div_le_self hCg.le hden) le_rfl))

theorem all_weighted_mode_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    plusMode ell hell n X Y T =
      Complex.exp (sPole ell hell n*((T-(|X|+|Y|):ℝ):ℂ))*
        QNMResidueAllPositions.normalizedResidue ell hell n X Y := by
  unfold plusMode QNMResidueAllPositions.normalizedResidue
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Strict inside: the actual selected-root displacement and actual
source-normalized residue bound give a geometric majorant. -/
theorem actual_all_plus_strict_inside (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) :
    Summable (fun n => ‖plusMode ell hell n X Y T‖) := by
  obtain ⟨Nb,C,hC,hb⟩ := actual_all_weighted_residue_bound ell hell hX hY
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  let δ := (T-(|X|+|Y|))/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs := (exponential_series δ hδ).mul_left C
  have hm : Summable (fun n => plusMode ell hell n X Y T) := by
    apply Summable.of_norm_bounded_eventually_nat _ hs
    filter_upwards [eventually_ge_atTop (max Nb Nr)] with n hn
    have hnb : Nb ≤ n := (le_max_left _ _).trans hn
    have hnr : Nr ≤ n := (le_max_right _ _).trans hn
    have hf := hroot n hnr
    rw [all_weighted_mode_dictionary,norm_mul,Complex.norm_exp]
    have hre : (sPole ell hell n*((T-(|X|+|Y|):ℝ):ℂ)).re = (sPole ell hell n).re*(T-(|X|+|Y|)) := by simp [Complex.mul_re]
    rw [hre]
    have he : Real.exp ((sPole ell hell n).re*(T-(|X|+|Y|))) ≤ Real.exp (-δ*(n:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hp := mul_le_mul_of_nonneg_right (center_real_bound n hf.mem_disk) (by linarith : 0 ≤ T-(|X|+|Y|))
      dsimp [δ]
      nlinarith
    exact (mul_le_mul he (hb n hnb) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  exact hm.norm

/-- Literal paired physical high-overtone tail; finite default prefix
values in the total root constructor have no role in convergence. -/
theorem actual_all_paired_strict_inside (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) (N : ℕ) :
    Summable (fun j => ‖pairedTail ell hell N X Y T j‖) := by
  have hs := (actual_all_plus_strict_inside ell hell hX hY hT).mul_left 2
  have hp : Summable (fun n => pairedMode ell hell n X Y T) := by
    apply Summable.of_norm_bounded_eventually_nat _ hs
    exact Eventually.of_forall (fun n => pairedMode_norm ell hell n X Y T)
  have hn := (summable_nat_add_iff N).mpr hp.norm
  simpa only [pairedTail,Nat.add_comm] using hn

theorem actual_all_paired_strict_inside_ordered (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) (N : ℕ) :
    Tendsto (pairedPartialSum ell hell N X Y T) atTop
      (𝓝 (∑' j, pairedTail ell hell N X Y T j)) :=
  (summable_norm_iff.mp (actual_all_paired_strict_inside ell hell hX hY hT N)).hasSum.tendsto_sum_nat

end RWZ.PhysicalQNMPaired
