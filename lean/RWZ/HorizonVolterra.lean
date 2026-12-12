import RWZ.PhysicalZerilli
import RWZ.BornEquation

/-! Positive-frequency horizon integral construction. The ordinary free
resolvent has a two-sided kernel; this one-sided horizon kernel is different.
Both use the existing mathlib integration/continuity tools, not numerical code. -/
namespace RWZ
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def horizonKernel (ν X u : ℝ) : ℝ := max 0 (1-exp (-ν*(X-u)))/ν

 theorem horizon_kernel_bounds {ν : ℝ} (hν : 0 < ν) (X u : ℝ) :
    0 ≤ horizonKernel ν X u ∧ horizonKernel ν X u ≤ 1/ν := by
  unfold horizonKernel
  constructor
  · exact div_nonneg (le_max_left _ _) hν.le
  · apply div_le_div_of_nonneg_right _ hν.le
    exact max_le zero_le_one (by linarith [exp_pos (-ν*(X-u))])

theorem horizon_kernel_left {ν X u : ℝ} (hν : 0 < ν) (hu : u ≤ X) :
    horizonKernel ν X u = (1-exp (-ν*(X-u)))/ν := by
  unfold horizonKernel
  rw [max_eq_right]
  have hh : exp (-ν*(X-u)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  linarith

theorem horizon_kernel_right {ν X u : ℝ} (hν : 0 < ν) (hu : X ≤ u) :
    horizonKernel ν X u = 0 := by
  unfold horizonKernel
  have hh : 1 ≤ exp (-ν*(X-u)) := one_le_exp_iff.mpr (by nlinarith)
  rw [max_eq_left (by linarith),zero_div]

/-- Actual horizon operator integrability, bound and continuity from L1 data. -/
theorem horizon_operator_control {ν A : ℝ} {V f : ℝ → ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hV : Integrable V) (hf : Continuous f)
    (hbound : ∀ u, |f u| ≤ A) :
    (∀ X, Integrable (fun u => horizonKernel ν X u*V u*f u) ∧
      |∫ u, horizonKernel ν X u*V u*f u| ≤ (A/ν)*potentialMass V) ∧
    Continuous (fun X => ∫ u, horizonKernel ν X u*V u*f u) := by
  have hmeas (X : ℝ) : AEStronglyMeasurable (fun u => horizonKernel ν X u*V u*f u) := by
    have hK : Continuous (fun u => horizonKernel ν X u) := by unfold horizonKernel; fun_prop
    exact (hK.aestronglyMeasurable.mul hV.aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hb (X u : ℝ) : ‖horizonKernel ν X u*V u*f u‖ ≤ (A/ν)*|V u| := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (horizon_kernel_bounds hν X u).1]
    calc
      _ ≤ ((1/ν)*|V u|)*A := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (horizon_kernel_bounds hν X u).2 (abs_nonneg _))
          (hbound u) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmajor : Integrable (fun u => (A/ν)*|V u|) := hV.abs.const_mul _
  have hi (X : ℝ) : Integrable (fun u => horizonKernel ν X u*V u*f u) :=
    hmajor.mono' (hmeas X) (Eventually.of_forall (hb X))
  constructor
  · intro X
    refine ⟨hi X, ?_⟩
    rw [←Real.norm_eq_abs]
    calc
      _ ≤ ∫ u, ‖horizonKernel ν X u*V u*f u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, (A/ν)*|V u| := integral_mono (hi X).norm hmajor (hb X)
      _ = _ := integral_const_mul _ _
  · apply continuous_of_dominated hmeas (fun X => Eventually.of_forall (hb X)) hmajor
    exact Eventually.of_forall (fun u => by unfold horizonKernel; fun_prop)

noncomputable def horizonTerm (V : ℝ → ℝ) (ν : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun X => ∫ u, horizonKernel ν X u*V u*horizonTerm V ν n u

/-- Uniform finite-iterate bound for the ACTUAL horizon integral kernel. -/
theorem horizon_term_control {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u) :
    ∀ n, Continuous (horizonTerm V ν n) ∧
      ∀ X, 0 ≤ horizonTerm V ν n X ∧ horizonTerm V ν n X ≤ (potentialMass V/ν)^n := by
  intro n
  induction n with
  | zero => constructor; exact continuous_const; intro X; simp [horizonTerm]
  | succ n ih =>
      have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
      have hA : 0 ≤ (potentialMass V/ν)^n := by positivity
      have hb (u : ℝ) : |horizonTerm V ν n u| ≤ (potentialMass V/ν)^n := by
        rw [abs_of_nonneg (ih.2 u).1]
        exact (ih.2 u).2
      have hctrl := horizon_operator_control hν hA hV ih.1 hb
      constructor
      · exact hctrl.2
      · intro X
        have hnon : 0 ≤ horizonTerm V ν (n+1) X := by
          apply integral_nonneg
          intro u
          exact mul_nonneg (mul_nonneg (horizon_kernel_bounds hν X u).1 (hpos u)) (ih.2 u).1
        refine ⟨hnon, ?_⟩
        have hh := (hctrl.1 X).2
        change |horizonTerm V ν (n+1) X| ≤ _ at hh
        rw [abs_of_nonneg hnon] at hh
        apply hh.trans_eq
        rw [pow_succ]
        ring
end RWZ
