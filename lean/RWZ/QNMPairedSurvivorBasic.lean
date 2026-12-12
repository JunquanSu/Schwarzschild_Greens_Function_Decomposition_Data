import RWZ.QNMFirstCorrectionSelected
import RWZ.PolarQNMPaired

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

noncomputable def beta (ell : ℕ) : ℝ := -QNMFirstCorrection.alpha ell/(3*Real.pi)
noncomputable def shift (ell : ℕ) : ℂ := (1-Complex.I)*(beta ell:ℂ)
noncomputable def eps (n : ℕ) : ℂ := ((Real.sqrt (realCenter n):ℝ):ℂ)⁻¹
noncomputable def negCount (X Y : ℝ) : ℕ := (if X<0 then 1 else 0)+(if Y<0 then 1 else 0)

theorem beta_pos (ell : ℕ) (hell : 2≤ell) : 0<beta ell := by
  unfold beta
  exact div_pos (neg_pos.mpr (QNMFirstCorrection.alpha_negative ell hell)) (by positivity)

theorem negCount_le_two (X Y : ℝ) : negCount X Y≤2 := by
  unfold negCount
  split_ifs <;> omega

/-- Subtractions are REAL, avoiding truncated natural subtraction. -/
noncomputable def coefficient (m : ℕ) (delta : ℝ) : ℂ :=
  (((1-2*(m:ℝ))*Real.pi+delta:ℝ):ℂ)-Complex.I*(((2-(m:ℝ))*Real.pi+delta:ℝ):ℂ)

noncomputable def imaginaryFactor (m : ℕ) (delta : ℝ) : ℝ := (2-(m:ℝ))*Real.pi+delta

theorem first_shift_dictionary (ell : ℕ) (R : ℝ) :
    QNMFirstCorrection.firstRootShift ell R=shift ell/(Real.sqrt R:ℂ) := by
  unfold QNMFirstCorrection.firstRootShift shift beta
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem eps_coe (n : ℕ) : eps n=((1/Real.sqrt (realCenter n):ℝ):ℂ) := by
  simp only [eps,Complex.ofReal_div,Complex.ofReal_one,one_div,Complex.ofReal_inv]

theorem eps_norm_le_one (n : ℕ) (hR : 1≤realCenter n) : ‖eps n‖≤1 := by
  rw [eps_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hR))).mpr
  simpa using Real.sqrt_le_sqrt hR

theorem eps_norm (n : ℕ) : ‖eps n‖=1/Real.sqrt (realCenter n) := by
  rw [eps,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),one_div]

theorem eps_norm_sq (n : ℕ) : ‖eps n‖^2=1/realCenter n := by
  rw [eps_norm,div_pow,one_pow,Real.sq_sqrt (realCenter_pos n).le]

theorem actual_root_first (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖(sPole ell hell n-PhysicalQNM.center n)-shift ell*eps n‖≤C/realCenter n := by
  simpa only [first_shift_dictionary,div_eq_mul_inv,eps] using
    QNMFirstCorrection.actual_selected_root_first ell hell

end RWZ.QNMPairedSurvivor
