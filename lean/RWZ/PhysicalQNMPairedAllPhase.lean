import RWZ.PhysicalQNMPairedPhase
import RWZ.PhysicalQNMPairedAllInside

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- This REAL coefficient is derived from the fixed center wave phase.
It does not change the normalization of any actual solution. -/
noncomputable def centerWeight (n : ℕ) (X : ℝ) : ℝ :=
  if 0 < X then 1 else -(2/3:ℝ)*(-1:ℝ)^n*Real.exp (2*Real.pi*height)

noncomputable def geometryWeight (n : ℕ) (X Y : ℝ) : ℝ := centerWeight n X*centerWeight n Y

theorem center_target_first (n : ℕ) (X : ℝ) :
    (QNMResidueAllPositions.centerTarget n X).1=(centerWeight n X:ℂ) := by
  by_cases hx : 0 < X
  · simp [QNMResidueAllPositions.centerTarget,QNMResidueAllPositions.target,centerWeight,hx]
  · simp only [QNMResidueAllPositions.centerTarget,QNMResidueAllPositions.target,if_neg hx,Prod.fst,
      QNMResidueAllPositions.center_left_mode,center_multiplier,centerWeight]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_one]
    linear_combination ((2/3:ℂ)*(-1:ℂ)^n*(Real.exp (2*Real.pi*height):ℂ))*Complex.I_mul_I

theorem center_weight_abs_lower (n : ℕ) (X : ℝ) : 1 ≤ |centerWeight n X| := by
  by_cases hx : 0 < X
  · simp [centerWeight,hx]
  · have hi : (centerWeight n X:ℂ)^2=(4/3:ℂ) := by
      rw [←center_target_first]
      simpa only [QNMResidueAllPositions.centerTarget,QNMResidueAllPositions.target,if_neg hx,Prod.fst] using
        QNMResidueAllPositions.center_left_square n
    have hr : (centerWeight n X)^2=(4/3:ℝ) := by
      have hh := congrArg Complex.re hi
      simpa [pow_two,Complex.mul_re] using hh
    nlinarith [sq_abs (centerWeight n X),abs_nonneg (centerWeight n X)]

theorem geometry_weight_abs_lower (n : ℕ) (X Y : ℝ) : 1 ≤ |geometryWeight n X Y| := by
  rw [geometryWeight,abs_mul]
  exact one_le_mul_of_one_le_of_one_le (center_weight_abs_lower n X) (center_weight_abs_lower n Y)

theorem geometry_weight_abs_upper (n : ℕ) (X Y : ℝ) :
    |geometryWeight n X Y| ≤ (1+PhysicalIncidenceN1.muBound (height+2))^2 := by
  have hx := (norm_fst_le (QNMResidueAllPositions.centerTarget n X)).trans
    (QNMResidueAllPositions.center_target_bound n X)
  have hy := (norm_fst_le (QNMResidueAllPositions.centerTarget n Y)).trans
    (QNMResidueAllPositions.center_target_bound n Y)
  rw [center_target_first,Complex.norm_real,Real.norm_eq_abs] at hx hy
  rw [geometryWeight,abs_mul,pow_two]
  exact mul_le_mul hx hy (abs_nonneg _) (by have := Real.exp_pos (2*Real.pi*(height+2)); positivity)

noncomputable def allLeadingMode (n : ℕ) (X Y T : ℝ) : ℂ :=
  (geometryWeight n X Y:ℂ)*leadingMode n (T-(|X|+|Y|))

noncomputable def allLeadingPair (n : ℕ) (X Y T : ℝ) : ℂ :=
  allLeadingMode n X Y T+conj (allLeadingMode n X Y T)

theorem all_leading_amplitude (n : ℕ) (X Y : ℝ) :
    (realCenter n:ℂ)*QNMResidueAllPositions.leading n X Y=
      (geometryWeight n X Y:ℂ)*(-(realCenter n:ℂ)*centerLeading n) := by
  simp only [QNMResidueAllPositions.leading,center_target_first,geometryWeight,Complex.ofReal_mul]
  ring

theorem all_leading_amplitude_norm (n : ℕ) (X Y : ℝ) :
    ‖(realCenter n:ℂ)*QNMResidueAllPositions.leading n X Y‖ ≤
      (1+PhysicalIncidenceN1.muBound (height+2))^2*phaseScale := by
  rw [all_leading_amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,center_leading_amplitude_norm]
  exact mul_le_mul_of_nonneg_right (geometry_weight_abs_upper n X Y) phaseScale_pos.le

theorem all_leading_pair_dictionary (n : ℕ) (X Y T : ℝ) :
    allLeadingPair n X Y T=(geometryWeight n X Y:ℂ)*leadingPair n (T-(|X|+|Y|)) := by
  simp only [allLeadingPair,allLeadingMode,map_mul,Complex.conj_ofReal,leadingPair]
  ring

theorem all_leading_pair_lower (n : ℕ) (X Y T : ℝ) :
    2*phaseScale*|Real.sin (height*(T-(|X|+|Y|)))| ≤ ‖allLeadingPair n X Y T‖ := by
  rw [all_leading_pair_dictionary,norm_mul,Complex.norm_real,Real.norm_eq_abs,leadingPair_norm]
  have hp : 0 ≤ 2*phaseScale*|Real.sin (height*(T-(|X|+|Y|)))| := by
    have := phaseScale_pos
    positivity
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (geometry_weight_abs_lower n X Y) hp

theorem all_leading_pair_zero_iff (n : ℕ) (X Y T : ℝ) :
    allLeadingPair n X Y T=0 ↔ Real.sin (height*(T-(|X|+|Y|)))=0 := by
  rw [all_leading_pair_dictionary,mul_eq_zero]
  have hc : (geometryWeight n X Y:ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le zero_lt_one (geometry_weight_abs_lower n X Y)))
  simp only [hc,false_or,leadingPair_zero_iff]

end RWZ.PhysicalQNMPaired
