import RWZ.QNMPairedSurvivorModel
import RWZ.QNMPairedSurvivorPhase

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

noncomputable def centeredModel (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y T : ℝ) : ℂ :=
  PhysicalQNMPaired.allLeadingMode n X Y T*
    relativeModel ell hell (negCount X Y) n (T-(|X|+|Y|))

noncomputable def firstModeCoefficient (ell n : ℕ) (X Y T : ℝ) : ℂ :=
  (beta ell:ℂ)*PhysicalQNMPaired.allLeadingMode n X Y T*
    coefficient (negCount X Y) (T-(|X|+|Y|))

theorem firstPairCoefficient_dictionary (ell n : ℕ) (X Y T : ℝ) :
    firstPairCoefficient ell n X Y T = firstModeCoefficient ell n X Y T+
      conj (firstModeCoefficient ell n X Y T) := by
  simp only [firstPairCoefficient,firstModeCoefficient,map_mul,Complex.conj_ofReal]
  ring

theorem centered_model_error (ell : ℕ) (hell : 2≤ell) (X Y T : ℝ) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧∀n : ℕ,N0≤n →
      ‖centeredModel ell hell n X Y T-
        (PhysicalQNMPaired.allLeadingMode n X Y T+firstModeCoefficient ell n X Y T*eps n)‖≤C/realCenter n := by
  obtain ⟨N0,C,hC,hb⟩ := relativeModel_first ell hell (negCount_le_two X Y) (T-(|X|+|Y|))
  let B := (1+PhysicalIncidenceN1.muBound (height+2))^2*PhysicalQNMPaired.phaseScale
  have hB : 0<B := by
    dsimp [B]
    have h := PhysicalQNMPaired.phaseScale_pos
    have hF := Real.exp_pos (2*Real.pi*(height+2))
    change 0<(1+Real.exp (2*Real.pi*(height+2)))^2*PhysicalQNMPaired.phaseScale
    positivity
  refine ⟨N0,B*C,mul_pos hB hC,?_⟩
  intro n hn
  have hnB : ‖PhysicalQNMPaired.allLeadingMode n X Y T‖≤B := by
    rw [PhysicalQNMPaired.allLeadingMode,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      PhysicalQNMPaired.leadingMode_norm]
    exact mul_le_mul_of_nonneg_right (PhysicalQNMPaired.geometry_weight_abs_upper n X Y)
      PhysicalQNMPaired.phaseScale_pos.le
  have hid : centeredModel ell hell n X Y T-
      (PhysicalQNMPaired.allLeadingMode n X Y T+firstModeCoefficient ell n X Y T*eps n)=
      PhysicalQNMPaired.allLeadingMode n X Y T*
        (relativeModel ell hell (negCount X Y) n (T-(|X|+|Y|))-
          (1+((beta ell:ℂ)*coefficient (negCount X Y) (T-(|X|+|Y|)))*eps n)) := by
    dsimp [centeredModel,firstModeCoefficient]
    ring
  rw [hid,norm_mul]
  exact (mul_le_mul hnB (hb n hn) (norm_nonneg _) hB.le).trans_eq (by ring)

end RWZ.QNMPairedSurvivor
