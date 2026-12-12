import RWZ.PhysicalQNMPaired
import RWZ.QNMParityTransfer

namespace RWZ.PolarQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- Clockwise time contribution of the SAME actual plus-bank Green
residue. It is a physical QNM only in the proved high-index tail. -/
noncomputable def plusMode (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  Complex.exp (sPole ell hell n*(T:ℂ))*QNMParityTransfer.zResidue ell hell n X Y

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
        (Complex.exp (sPole ell hell n*((X+Y:ℝ):ℂ))*QNMParityTransfer.zResidue ell hell n X Y) := by
  unfold plusMode
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring


noncomputable def parityWeight (X Y : ℝ) : ℂ := QNMParityTransfer.spatialSign X*QNMParityTransfer.spatialSign Y

theorem parityWeight_norm (X Y : ℝ) : ‖parityWeight X Y‖=1 := by
  rw [parityWeight,norm_mul,QNMParityTransfer.spatialSign_norm,QNMParityTransfer.spatialSign_norm,one_mul]

theorem parityWeight_conj (X Y : ℝ) : conj (parityWeight X Y)=parityWeight X Y := by
  unfold parityWeight QNMParityTransfer.spatialSign
  split_ifs <;> norm_num

noncomputable def scaledMode (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  (realCenter n:ℂ)*Complex.exp ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*plusMode ell hell n X Y T

noncomputable def scaledPair (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  (realCenter n:ℂ)*Complex.exp ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ))*pairedMode ell hell n X Y T

theorem scaledPair_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    scaledPair ell hell n X Y T=scaledMode ell hell n X Y T+conj (scaledMode ell hell n X Y T) := by
  simp only [scaledPair,scaledMode,pairedMode,map_mul,←Complex.exp_conj,Complex.conj_ofReal]
  ring

theorem all_weighted_mode_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    plusMode ell hell n X Y T=
      Complex.exp (sPole ell hell n*((T-(|X|+|Y|):ℝ):ℂ))*QNMParityTransfer.normalizedZResidue ell hell n X Y := by
  unfold plusMode QNMParityTransfer.normalizedZResidue
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

end RWZ.PolarQNMPaired
