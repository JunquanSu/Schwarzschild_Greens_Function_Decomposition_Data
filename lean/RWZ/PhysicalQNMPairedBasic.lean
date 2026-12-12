import RWZ.PhysicalQNMExcitation
import RWZ.HorizonPhysicalModesConvergence

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- Clockwise time contribution of the SAME actual plus-bank Green
residue. It is a physical QNM only in the proved high-index tail. -/
noncomputable def plusMode (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  Complex.exp (sPole ell hell n*(T:ℂ))*residueValue ell hell n X Y

/-- The actual opposite-bank interpretation of this conjugate term is
proved separately; no arbitrary columns or model poles enter this pair. -/
noncomputable def pairedMode (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  plusMode ell hell n X Y T+conj (plusMode ell hell n X Y T)

noncomputable def pairedTail (ell : ℕ) (hell : 2 ≤ ell) (N : ℕ) (X Y T : ℝ) (j : ℕ) : ℂ :=
  pairedMode ell hell (N+j) X Y T

noncomputable def pairedPartialSum (ell : ℕ) (hell : 2 ≤ ell) (N : ℕ) (X Y T : ℝ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range m, pairedTail ell hell N X Y T j

theorem pairedMode_real (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    pairedMode ell hell n X Y T = (2*(plusMode ell hell n X Y T).re:ℝ) := by
  apply Complex.ext <;> simp [pairedMode]
  ring

theorem pairedMode_norm (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    ‖pairedMode ell hell n X Y T‖ ≤ 2*‖plusMode ell hell n X Y T‖ := by
  exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj]; ring)

theorem weighted_mode_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    plusMode ell hell n X Y T =
      Complex.exp (sPole ell hell n*((T-X-Y:ℝ):ℂ))*
        (Complex.exp (sPole ell hell n*((X+Y:ℝ):ℂ))*residueValue ell hell n X Y) := by
  unfold plusMode
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem center_real_bound (n : ℕ) {z : ℂ} (hz : z ∈ closedBall (PhysicalQNM.center n) radius) :
    z.re ≤ -(n:ℝ)/2 := by
  have hh := (Complex.abs_re_le_norm (z-PhysicalQNM.center n)).trans
    (show ‖z-PhysicalQNM.center n‖ ≤ radius by simpa only [mem_closedBall,dist_eq_norm] using hz)
  have hr : (z-PhysicalQNM.center n).re=z.re+realCenter n := by simp [PhysicalQNM.center]
  rw [hr] at hh
  have he := (abs_le.mp hh).2
  unfold realCenter at he
  linarith [radius_clearance]

end RWZ.PhysicalQNMPaired
