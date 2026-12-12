import RWZ.PolarQNMPairedBasic

namespace RWZ.PolarQNMPaired
open Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- Same actual selected roots and same exponential normalization. -/
theorem scaled_mode_parity_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y T : ℝ) :
    scaledMode ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledMode ell hell n X Y T=
      Complex.exp ((sPole ell hell n+(realCenter n:ℂ))*((T-(|X|+|Y|):ℝ):ℂ))*
        ((realCenter n:ℂ)*(QNMParityTransfer.normalizedZResidue ell hell n X Y+
          parityWeight X Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y)) := by
  rw [scaledMode,PhysicalQNMPaired.allScaledMode,all_weighted_mode_dictionary,
    PhysicalQNMPaired.all_weighted_mode_dictionary,add_mul,Complex.exp_add]
  ring

/-- The actual O(R^-2) residue defect becomes O(R^-1) after removing
the mode's real exponential and multiplying by R. No desired bound input. -/
theorem actual_scaled_mode_parity_error (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖scaledMode ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledMode ell hell n X Y T‖≤C/realCenter n := by
  obtain ⟨Np,CP,hCP,hP⟩ := QNMParityTransfer.actual_residue_parity_error ell hell hX hY
  obtain ⟨Nr,CR,_hCR,hroot⟩ := actual_physical_qnm_zeros ell hell
  let δ := T-(|X|+|Y|)
  let E := Real.exp (radius*|δ|)
  have hE : 0<E := Real.exp_pos _
  refine ⟨max Np Nr,E*CP,mul_pos hE hCP,?_⟩
  intro n hn
  have hf := hroot n ((le_max_right _ _).trans hn)
  have hRp := realCenter_pos n
  have hd : ‖sPole ell hell n-PhysicalQNM.center n‖≤radius := by
    simpa only [mem_closedBall,dist_eq_norm] using hf.mem_disk
  have heq : ((sPole ell hell n+(realCenter n:ℂ))*(δ:ℂ)).re=
      ((sPole ell hell n-PhysicalQNM.center n)*(δ:ℂ)).re := by
    simp [PhysicalQNM.center,Complex.mul_re,Complex.mul_im]
  have he : ‖Complex.exp ((sPole ell hell n+(realCenter n:ℂ))*(δ:ℂ))‖≤E := by
    rw [Complex.norm_exp,heq]
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  have hp : ‖QNMParityTransfer.normalizedZResidue ell hell n X Y+
      parityWeight X Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y‖≤CP/(realCenter n)^2 := by
    simpa only [parityWeight,mul_assoc] using hP n ((le_max_left _ _).trans hn)
  rw [scaled_mode_parity_dictionary,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRp]
  calc
    _ ≤ E*(realCenter n*(CP/(realCenter n)^2)) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left hp hRp.le) (by positivity) hE.le
    _ = _ := by field_simp;ring

theorem actual_scaled_pair_parity_error (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖scaledPair ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledPair ell hell n X Y T‖≤C/realCenter n := by
  obtain ⟨N0,C,hC,hb⟩ := actual_scaled_mode_parity_error ell hell hX hY T
  refine ⟨N0,2*C,by positivity,?_⟩
  intro n hn
  have he : scaledPair ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledPair ell hell n X Y T=
      (scaledMode ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledMode ell hell n X Y T)+
      conj (scaledMode ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledMode ell hell n X Y T) := by
    rw [scaledPair_dictionary,PhysicalQNMPaired.allScaledPair_dictionary]
    simp only [map_add,map_mul,parityWeight_conj]
    ring
  rw [he]
  exact ((norm_add_le _ _).trans_eq (by rw [Complex.norm_conj];ring)).trans
    ((mul_le_mul_of_nonneg_left (hb n hn) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end RWZ.PolarQNMPaired
