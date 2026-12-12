import RWZ.QNMPairedSurvivorSource
import RWZ.QNMPairedSurvivorLower

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

/-- The ACTUAL source-residue bridge is consumed here. All desired
radial, root-shift, excitation and remainder bounds are theorem outputs. -/
theorem actual_centered_model_error (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖PhysicalQNMPaired.allScaledMode ell hell n X Y T-centeredModel ell hell n X Y T‖≤C/realCenter n := by
  obtain ⟨Ng,Cg,hCg,hg⟩ := QNMFirstRadialResidue.actual_normalized_residue_model ell hell hX hY
  obtain ⟨Nr,Cr,_hCr,hr⟩ := actual_physical_qnm_zeros ell hell
  let delta := T-(|X|+|Y|)
  let B := Real.exp (radius*|delta|)
  have hB : 0<B := Real.exp_pos _
  refine ⟨max Ng Nr,B*Cg,mul_pos hB hCg,?_⟩
  intro n hn
  have hf := hr n ((le_max_right _ _).trans hn)
  have hR := realCenter_pos n
  have hnorm : ‖sPole ell hell n-PhysicalQNM.center n‖≤radius := by
    simpa only [mem_closedBall,dist_eq_norm] using hf.mem_disk
  have hs0 := hf.frequency_nonzero
  have he : ‖Complex.exp ((sPole ell hell n-PhysicalQNM.center n)*(delta:ℂ))‖≤B := by
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)))
  have hid : PhysicalQNMPaired.allScaledMode ell hell n X Y T-centeredModel ell hell n X Y T=
      Complex.exp (-Complex.I*(height:ℂ)*(delta:ℂ))*
        Complex.exp ((sPole ell hell n-PhysicalQNM.center n)*(delta:ℂ))*
          ((realCenter n:ℂ)*(QNMResidueAllPositions.normalizedResidue ell hell n X Y-
            QNMFirstRadialResidue.firstResidueModel ell (realCenter n) (sPole ell hell n) X Y)) := by
    rw [PhysicalQNMPaired.allScaledMode_dictionary,centered_source_dictionary ell hell n hX hY T hs0]
    dsimp [delta,QNMResidueAllPositions.normalizedResidue]
    ring
  rw [hid,norm_mul,norm_mul,PhysicalQNMPaired.phase_norm,one_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (realCenter_pos n)]
  exact (mul_le_mul he (mul_le_mul_of_nonneg_left (hg n ((le_max_left _ _).trans hn)) (realCenter_pos n).le)
    (mul_nonneg hR.le (norm_nonneg _)) hB.le).trans_eq (by
      simp only [div_eq_mul_inv,inv_pow]
      linear_combination (B*Cg*(realCenter n)⁻¹)*(mul_inv_cancel₀ hR.ne'))

/-- Actual centered single-bank time-mode first correction with O(1/R)
scaled remainder, ALL fixed nonzero spatial positions. -/
theorem actual_scaled_mode_first (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖PhysicalQNMPaired.allScaledMode ell hell n X Y T-
        (PhysicalQNMPaired.allLeadingMode n X Y T+firstModeCoefficient ell n X Y T*eps n)‖≤C/realCenter n := by
  obtain ⟨Na,Ca,hCa,ha⟩ := actual_centered_model_error ell hell hX hY T
  obtain ⟨Nm,Cm,hCm,hm⟩ := centered_model_error ell hell X Y T
  refine ⟨max Na Nm,Ca+Cm,add_pos hCa hCm,?_⟩
  intro n hn
  exact (norm_sub_le_norm_sub_add_norm_sub _ (centeredModel ell hell n X Y T) _).trans
    ((add_le_add (ha n ((le_max_left _ _).trans hn)) (hm n ((le_max_right _ _).trans hn))).trans_eq (by ring))

/-- Genuine opposite-bank pairing from the frozen physical conjugacy,
not a model partner. The first surviving coefficient is explicit. -/
theorem actual_scaled_pair_first (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖PhysicalQNMPaired.allScaledPair ell hell n X Y T-
        (PhysicalQNMPaired.allLeadingPair n X Y T+firstPairCoefficient ell n X Y T*eps n)‖≤C/realCenter n := by
  obtain ⟨N0,C,hC,hb⟩ := actual_scaled_mode_first ell hell hX hY T
  refine ⟨N0,2*C,by positivity,?_⟩
  intro n hn
  have hid : PhysicalQNMPaired.allScaledPair ell hell n X Y T-
      (PhysicalQNMPaired.allLeadingPair n X Y T+firstPairCoefficient ell n X Y T*eps n)=
      (PhysicalQNMPaired.allScaledMode ell hell n X Y T-
        (PhysicalQNMPaired.allLeadingMode n X Y T+firstModeCoefficient ell n X Y T*eps n))+
      conj (PhysicalQNMPaired.allScaledMode ell hell n X Y T-
        (PhysicalQNMPaired.allLeadingMode n X Y T+firstModeCoefficient ell n X Y T*eps n)) := by
    rw [PhysicalQNMPaired.allScaledPair_dictionary,firstPairCoefficient_dictionary]
    simp only [PhysicalQNMPaired.allLeadingPair,map_sub,map_add,map_mul,eps_coe,Complex.conj_ofReal]
    ring
  rw [hid]
  exact ((norm_add_le _ _).trans_eq (by rw [Complex.norm_conj];ring)).trans
    ((mul_le_mul_of_nonneg_left (hb n hn) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end RWZ.QNMPairedSurvivor
