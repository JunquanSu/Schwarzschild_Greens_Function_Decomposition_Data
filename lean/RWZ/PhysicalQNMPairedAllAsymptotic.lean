import RWZ.PhysicalQNMPairedAllPhase
import RWZ.PhysicalQNMPairedAsymptotic

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

noncomputable def allScaledMode (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  (realCenter n:ℂ)*Complex.exp ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*plusMode ell hell n X Y T

noncomputable def allScaledPair (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  (realCenter n:ℂ)*Complex.exp ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*pairedMode ell hell n X Y T

theorem allScaledPair_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    allScaledPair ell hell n X Y T = allScaledMode ell hell n X Y T+conj (allScaledMode ell hell n X Y T) := by
  simp only [allScaledPair,allScaledMode,pairedMode,map_mul,←Complex.exp_conj,Complex.conj_ofReal]
  ring

theorem allScaledMode_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    allScaledMode ell hell n X Y T =
      Complex.exp (-Complex.I*(height:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*
        (Complex.exp ((sPole ell hell n-PhysicalQNM.center n)*((T-(|X|+|Y|):ℝ):ℂ))*
          ((realCenter n:ℂ)*(Complex.exp (sPole ell hell n*(((|X|+|Y|):ℝ):ℂ))*residueValue ell hell n X Y))) := by
  have he : Complex.exp ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*
      Complex.exp (sPole ell hell n*((T-(|X|+|Y|):ℝ):ℂ)) =
      Complex.exp (-Complex.I*(height:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*
      Complex.exp ((sPole ell hell n-PhysicalQNM.center n)*((T-(|X|+|Y|):ℝ):ℂ)) := by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    unfold PhysicalQNM.center
    ring
  rw [allScaledMode,all_weighted_mode_dictionary]
  calc
    _ = (Complex.exp ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*
      Complex.exp (sPole ell hell n*((T-(|X|+|Y|):ℝ):ℂ)))*
      ((realCenter n:ℂ)*(Complex.exp (sPole ell hell n*(((|X|+|Y|):ℝ):ℂ))*residueValue ell hell n X Y)) := by dsimp [QNMResidueAllPositions.normalizedResidue]; ring
    _ = _ := by rw [he]; ring

theorem actual_all_scaled_mode_error (ell : ℕ) (hell : 2 ≤ ell) {X Y : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (T : ℝ) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖allScaledMode ell hell n X Y T-allLeadingMode n X Y T‖ ≤ C/Real.sqrt (realCenter n) := by
  obtain ⟨Ng,Cg,hCg,hG⟩ := QNMResidueAllPositions.actual_residue_rate ell hell hX hY
  obtain ⟨Nr,Cr,hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  let δ := T-(|X|+|Y|)
  let D := |δ| * Cr/(2*Real.pi)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 D
  let B := (1+PhysicalIncidenceN1.muBound (height+2))^2*phaseScale
  have hF : 0 < PhysicalIncidenceN1.muBound (height+2) := Real.exp_pos _
  have hB : 0 < B := by dsimp [B]; have := phaseScale_pos; positivity
  let C := 2*Cg+2*D*B
  refine ⟨max Ng (max Nr Nc),C,by dsimp [C]; have := phaseScale_pos; positivity,?_⟩
  intro n hn
  have hng : Ng ≤ n := (le_max_left _ _).trans hn
  have hnr : Nr ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc : Nc ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hf := hroot n hnr
  have hsmall := (hcut n hnc).2.2.2
  have hR := realCenter_pos n
  let a := (sPole ell hell n-PhysicalQNM.center n)*(δ:ℂ)
  let v := (realCenter n:ℂ)*(Complex.exp (sPole ell hell n*(((|X|+|Y|):ℝ):ℂ))*residueValue ell hell n X Y)
  let b := (realCenter n:ℂ)*QNMResidueAllPositions.leading n X Y
  have ha : ‖a‖ ≤ D/Real.sqrt (realCenter n) := by
    rw [show a=(δ:ℂ)*(sPole ell hell n-PhysicalQNM.center n) by dsimp [a]; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hf.displacement (abs_nonneg _)).trans_eq (by dsimp [D]; ring)
  have ha1 : ‖a‖ ≤ 1 := (ha.trans hsmall).trans (by norm_num)
  have he : ‖Complex.exp a-1‖ ≤ 2*D/Real.sqrt (realCenter n) :=
    ((Complex.norm_exp_sub_one_le ha1).trans (mul_le_mul_of_nonneg_left ha (by norm_num))).trans_eq (by ring)
  have hen : ‖Complex.exp a‖ ≤ 2 := by
    have hh := norm_add_le (Complex.exp a-1) 1
    simp only [sub_add_cancel,norm_one] at hh
    have h2 := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 2)
    have he' : ‖Complex.exp a-1‖ ≤ 2*(D/Real.sqrt (realCenter n)) := by simpa only [mul_div_assoc] using he
    linarith [hh,he',h2]
  have hv : ‖v-b‖ ≤ Cg/Real.sqrt (realCenter n) := by
    have hid : v-b=(realCenter n:ℂ)*
        (QNMResidueAllPositions.normalizedResidue ell hell n X Y-QNMResidueAllPositions.leading n X Y) := by dsimp [v,b,QNMResidueAllPositions.normalizedResidue]; ring
    rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left (hG n hng) hR.le).trans_eq (by field_simp; ring)
  have hbn : ‖b‖ ≤ B := all_leading_amplitude_norm n X Y
  have hid : allScaledMode ell hell n X Y T-allLeadingMode n X Y T =
      Complex.exp (-Complex.I*(height:ℂ)*(δ:ℂ))*
        (Complex.exp a*(v-b)+(Complex.exp a-1)*b) := by
    rw [allScaledMode_dictionary]
    dsimp [allLeadingMode,leadingMode,geometryWeight,a,v,b,δ]
    rw [QNMResidueAllPositions.leading,center_target_first,center_target_first]
    push_cast
    ring
  rw [hid,norm_mul,phase_norm,one_mul]
  calc
    _ ≤ ‖Complex.exp a‖*‖v-b‖+‖Complex.exp a-1‖*‖b‖ := by
      simpa only [norm_mul] using norm_add_le (Complex.exp a*(v-b)) ((Complex.exp a-1)*b)
    _ ≤ 2*(Cg/Real.sqrt (realCenter n))+(2*D/Real.sqrt (realCenter n))*B := by
      exact add_le_add (mul_le_mul hen hv (norm_nonneg _) (by norm_num))
        (mul_le_mul he hbn (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [C]; ring

/-- Full ACTUAL paired asymptotic after removing its real exponential
scale. This bound has no desired paired-mode or derivative premise. -/
theorem actual_all_scaled_pair_error (ell : ℕ) (hell : 2 ≤ ell) {X Y : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (T : ℝ) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖allScaledPair ell hell n X Y T-allLeadingPair n X Y T‖ ≤ C/Real.sqrt (realCenter n) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_all_scaled_mode_error ell hell hX hY T
  refine ⟨N0,2*C,by positivity,?_⟩
  intro n hn
  have hid : allScaledPair ell hell n X Y T-allLeadingPair n X Y T =
      (allScaledMode ell hell n X Y T-allLeadingMode n X Y T)+
        conj (allScaledMode ell hell n X Y T-allLeadingMode n X Y T) := by
    rw [allScaledPair_dictionary]
    simp only [allLeadingPair,map_sub]
    ring
  rw [hid]
  exact ((norm_add_le _ _).trans_eq (by rw [Complex.norm_conj]; ring)).trans
    ((mul_le_mul_of_nonneg_left (hb n hn) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end RWZ.PhysicalQNMPaired
