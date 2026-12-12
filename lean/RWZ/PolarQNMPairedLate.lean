import RWZ.PolarQNMPairedBasic

namespace RWZ.PolarQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem actual_weighted_residue_bound (ell : ℕ) (hell : 2 ≤ ell) {X Y : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0<C ∧ ∀n : ℕ,N0≤n →
      ‖QNMParityTransfer.normalizedZResidue ell hell n X Y‖≤C := by
  obtain ⟨Nr,CR,hCR,hR⟩ := PhysicalQNMPaired.actual_all_weighted_residue_bound ell hell hX hY
  obtain ⟨Np,CP,hCP,hP⟩ := QNMParityTransfer.actual_residue_parity_error ell hell hX hY
  refine ⟨max Nr (max Np 2),CR+CP,by positivity,?_⟩
  intro n hn
  have hnr := (le_max_left _ _).trans hn
  have hnp := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : (2:ℝ)≤(n:ℝ) := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hR1 : 1≤realCenter n := by unfold realCenter;linarith
  have ht := norm_add_le
    (QNMParityTransfer.normalizedZResidue ell hell n X Y+parityWeight X Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y)
    (-(parityWeight X Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y))
  rw [add_neg_cancel_right,norm_neg,norm_mul,parityWeight_norm,one_mul] at ht
  have he : ‖QNMParityTransfer.normalizedZResidue ell hell n X Y+parityWeight X Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y‖≤CP/(realCenter n)^2 := by
    simpa only [parityWeight,mul_assoc] using hP n hnp
  exact ht.trans ((add_le_add he (hR n hnr)).trans
    (by have hp : CP/(realCenter n)^2≤CP := div_le_self hCP.le (by nlinarith);linarith))

/-- Strict inside: the actual selected-root displacement and actual
source-normalized residue bound give a geometric majorant. -/
theorem actual_plus_strict_late (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) :
    Summable (fun n => ‖plusMode ell hell n X Y T‖) := by
  obtain ⟨Nb,C,hC,hb⟩ := actual_weighted_residue_bound ell hell hX hY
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
      have hp := mul_le_mul_of_nonneg_right (PhysicalQNMPaired.center_real_bound n hf.mem_disk) (by linarith : 0 ≤ T-(|X|+|Y|))
      dsimp [δ]
      nlinarith
    exact (mul_le_mul he (hb n hnb) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  exact hm.norm

/-- Literal paired physical high-overtone tail; finite default prefix
values in the total root constructor have no role in convergence. -/
theorem actual_paired_strict_late (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) (N : ℕ) :
    Summable (fun j => ‖pairedTail ell hell N X Y T j‖) := by
  have hs := (actual_plus_strict_late ell hell hX hY hT).mul_left 2
  have hp : Summable (fun n => pairedMode ell hell n X Y T) := by
    apply Summable.of_norm_bounded_eventually_nat _ hs
    exact Eventually.of_forall (fun n => pairedMode_norm ell hell n X Y T)
  have hn := (summable_nat_add_iff N).mpr hp.norm
  simpa only [pairedTail,Nat.add_comm] using hn

theorem actual_paired_strict_late_ordered (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) (N : ℕ) :
    Tendsto (pairedPartialSum ell hell N X Y T) atTop
      (𝓝 (∑' j, pairedTail ell hell N X Y T j)) :=
  (summable_norm_iff.mp (actual_paired_strict_late ell hell hX hY hT N)).hasSum.tendsto_sum_nat

end RWZ.PolarQNMPaired
