import RWZ.LowFrequencyActualHorizon
import RWZ.HorizonArcPhysical
import RWZ.HorizonSplitResidue
import RWZ.ASFrequencyIndentationPole

namespace RWZ.HorizonOriginDirect
open Complex Real Set Filter ExteriorJost
open scoped Topology

noncomputable def sourceProduct (p : Parity) (ell : ℕ) (X Y : ℝ) : ℂ :=
  (staticInfinityHorizon p ell X:ℂ)*(staticInfinityHorizon p ell Y:ℂ)

noncomputable def weightedDirectK (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-Complex.I*k*(T:ℂ))*horizonDirectSplitK (horizonArcExpansion p ell hell) k X Y

noncomputable def numeratorK (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k : ℂ) : ℂ :=
  -Complex.I/2*Complex.exp (-Complex.I*k*(T:ℂ))*
    canonicalHorizon (horizonArcExpansion p ell hell) (-Complex.I*k) (min X Y)*
    canonicalHorizon (horizonArcExpansion p ell hell) (Complex.I*k) (max X Y)

theorem actual_horizon_zero (p : Parity) (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    canonicalHorizon (horizonArcExpansion p ell hell) 0 X=(staticInfinityHorizon p ell X:ℂ) := by
  have he : horizonArcExpansion p ell hell=staticInfinityExpansion p ell hell := by cases p <;> rfl
  rw [he]
  exact static_infinity_actual_horizon p ell hell X

theorem actual_source_product_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    sourceProduct p ell X Y≠0 := by
  have hpos (Z : ℝ) : 0<staticInfinityHorizon p ell Z :=
    (pow_pos (by linarith [exterior_rho_gt_one Z]) 3).trans_le
      (static_infinity_horizon_ge_cube p ell hell Z)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hpos X).ne')
    (Complex.ofReal_ne_zero.mpr (hpos Y).ne')

theorem actual_numerator_at_zero (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    numeratorK p ell hell T X Y 0=-Complex.I/2*sourceProduct p ell X Y := by
  simp only [numeratorK,mul_zero,zero_mul,Complex.exp_zero,mul_one,actual_horizon_zero]
  rw [mul_assoc,horizon_same_mode_ordering (fun Z => (staticInfinityHorizon p ell Z:ℂ)) X Y]
  rfl

theorem actual_numerator_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    AnalyticAt ℂ (numeratorK p ell hell T X Y) 0 := by
  have hm := (low_frequency_actual_horizon_rows_analytic (horizonArcExpansion p ell hell)
    (min X Y) 0 (by norm_num)).1
  have hM := (low_frequency_actual_horizon_rows_analytic (horizonArcExpansion p ell hell)
    (max X Y) 0 (by norm_num)).1
  have hn : AnalyticAt ℂ (fun k => canonicalHorizon (horizonArcExpansion p ell hell)
      (-Complex.I*k) (min X Y)) 0 := by
    exact hm.comp_of_eq (f:=fun k : ℂ => -Complex.I*k) (by fun_prop) (by simp)
  have hp : AnalyticAt ℂ (fun k => canonicalHorizon (horizonArcExpansion p ell hell)
      (Complex.I*k) (max X Y)) 0 := by
    exact hM.comp_of_eq (f:=fun k : ℂ => Complex.I*k) (by fun_prop) (by simp)
  exact ((analyticAt_const.mul (by fun_prop : AnalyticAt ℂ
    (fun k : ℂ => Complex.exp (-Complex.I*k*(T:ℂ))) 0)).mul hn).mul hp

theorem actual_numerator_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hk : k≠0) :
    numeratorK p ell hell T X Y k=k*weightedDirectK p ell hell T X Y k := by
  dsimp [numeratorK,weightedDirectK,horizonDirectSplitK,horizonDirectSplit]
  simp only [neg_mul,neg_neg]
  field_simp [hk]
  ring_nf
  simp

end RWZ.HorizonOriginDirect
