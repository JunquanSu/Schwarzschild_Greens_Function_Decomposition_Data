import RWZ.Resolvent

namespace RWZ
open Real MeasureTheory Filter

noncomputable def potentialMass (V : ℝ → ℝ) : ℝ := ∫ z, |V z|

noncomputable def bornTerm (V : ℝ → ℝ) (k : ℂ) (y : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun x => freeKernel k x y
  | n+1 => fun x => ∫ z, freeKernel k x z*(V z:ℂ)*bornTerm V k y n z

theorem born_measurable {V : ℝ → ℝ} {f : ℝ → ℂ} (k : ℂ) (x : ℝ)
    (hV : Integrable V) (hf : Continuous f) :
    AEStronglyMeasurable (fun z => freeKernel k x z*(V z:ℂ)*f z) := by
  have hK : Continuous (fun z => freeKernel k x z) := by unfold freeKernel; fun_prop
  exact (hK.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable)).mul hf.aestronglyMeasurable

/-- Continuity of the actual integral operator follows by dominated convergence. -/
theorem born_operator_continuous {k : ℂ} {V : ℝ → ℝ} {f : ℝ → ℂ} {A : ℝ}
    (hk : 0 ≤ k.im) (hV : Integrable V) (hf : Continuous f)
    (hb : ∀ z, ‖f z‖ ≤ A) :
    Continuous (fun x => ∫ z, freeKernel k x z*(V z:ℂ)*f z) := by
  let B : ℝ → ℝ := fun z => (A/(2*‖k‖))*|V z|
  apply continuous_of_dominated (bound := B)
  · intro x
    exact born_measurable k x hV hf
  · intro x
    apply Eventually.of_forall
    intro z
    rw [norm_mul,norm_mul,free_kernel_norm,Complex.norm_real,Real.norm_eq_abs]
    have he : Real.exp (-k.im*|x-z|) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (abs_nonneg _)
    calc
      _ ≤ (1/(2*‖k‖)*|V z|)*A := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity)) (abs_nonneg _)
        · exact hb z
        · exact norm_nonneg _
        · positivity
      _ = B z := by dsimp [B]; ring
  · exact hV.abs.const_mul _
  · apply Eventually.of_forall
    intro z
    unfold freeKernel
    fun_prop

/-- Finite Born iterates: the complete weighted bound and continuity, proved
from an L1 potential, with no assumed measurability of unknown iterates. -/
theorem born_term_control {k : ℂ} {V : ℝ → ℝ} (y : ℝ)
    (hk : 0 ≤ k.im) (hV : Integrable V) :
    ∀ n : ℕ, Continuous (bornTerm V k y n) ∧
      ∀ x, ‖bornTerm V k y n x‖ ≤
        ((1/(2*‖k‖))*(potentialMass V/(2*‖k‖))^n)*Real.exp (-k.im*|x-y|) := by
  intro n
  induction n with
  | zero =>
      constructor
      · unfold bornTerm freeKernel
        fun_prop
      · intro x
        simp only [bornTerm,free_kernel_norm,pow_zero,mul_one]
        exact le_of_eq (by ring)
  | succ n ih =>
      let A := (1/(2*‖k‖))*(potentialMass V/(2*‖k‖))^n
      have hQ : 0 ≤ potentialMass V := integral_nonneg (fun z => abs_nonneg _)
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hfb (z : ℝ) : ‖bornTerm V k y n z‖ ≤ A := by
        apply (ih.2 z).trans
        apply mul_le_of_le_one_right hA
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (abs_nonneg _)
      constructor
      · exact born_operator_continuous hk hV ih.1 hfb
      · intro x
        have h := (born_step_bound hk hA x y hV (born_measurable k x hV ih.1) ih.2).2
        change ‖∫ z, freeKernel k x z*(V z:ℂ)*bornTerm V k y n z‖ ≤ _
        apply h.trans_eq
        dsimp [A, potentialMass]
        rw [pow_succ]
        ring

/-- Summability and the exact Neumann bound for the explicitly constructed Born
kernel. Identification with the boundary-normalized Jost quotient is separate. -/
theorem born_series_bound {k : ℂ} {V : ℝ → ℝ} (x y : ℝ)
    (hk : 0 ≤ k.im) (hV : Integrable V) (hsmall : potentialMass V < 2*‖k‖) :
    Summable (fun n => bornTerm V k y n x) ∧
    ‖∑' n, bornTerm V k y n x‖ ≤ Real.exp (-k.im*|x-y|)/(2*‖k‖-potentialMass V) := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun z => abs_nonneg _)
  have hR : 0 < 2*‖k‖ := lt_of_le_of_lt hQ hsmall
  let r := potentialMass V/(2*‖k‖)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hR).mpr hsmall
  let E := Real.exp (-k.im*|x-y|)/(2*‖k‖)
  have hsum : HasSum (fun n : ℕ => E*r^n) (E*(1-r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left E
  have hb (n : ℕ) : ‖bornTerm V k y n x‖ ≤ E*r^n := by
    apply ((born_term_control y hk hV n).2 x).trans_eq
    dsimp [E,r]
    ring
  refine ⟨Summable.of_norm_bounded _ hsum.summable hb, ?_⟩
  apply (tsum_of_norm_bounded hsum hb).trans_eq
  dsimp [E,r]
  field_simp
end RWZ
