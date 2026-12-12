import RWZ.ExteriorInverseControls
import RWZ.GreenKernelVolterraMass

/-! Complex-valued potential extension of the proved ordered Volterra
kernel. The old real-potential solution is not used as a complex solution.
The real cumulative-mass primitive is reused with V=norm W. -/
namespace RWZ.ExteriorJost
open Set MeasureTheory Filter
open scoped Topology

noncomputable def mass (W : ℝ → ℂ) : ℝ := ∫ u, ‖W u‖
noncomputable def pastMass (W : ℝ → ℂ) (x : ℝ) : ℝ :=
  GreenKernel.Volt.partialMass (fun u => ‖W u‖) x

theorem mass_nonneg (W : ℝ → ℂ) : 0 ≤ mass W := integral_nonneg (fun _ => norm_nonneg _)
theorem norm_mass (W : ℝ → ℂ) : potentialMass (fun u => ‖W u‖) = mass W := by
  simp only [potentialMass,mass,abs_of_nonneg (norm_nonneg _)]
theorem partial_nonneg (W : ℝ → ℂ) (x : ℝ) : 0 ≤ pastMass W x :=
  GreenKernel.Volt.partialMass_nonneg _ _
theorem partial_le {W : ℝ → ℂ} (hW : Integrable W) (x : ℝ) : pastMass W x ≤ mass W := by
  simpa only [norm_mass] using GreenKernel.Volt.partialMass_le hW.norm x

theorem moment_integrable {W : ℝ → ℂ} (hW : Integrable W) (hc : Continuous W) (n : ℕ) :
    Integrable (fun u => ‖W u‖*(pastMass W u)^n) := by
  simpa only [pastMass,abs_of_nonneg (norm_nonneg _)] using
    GreenKernel.Volt.massMoment_integrable hW.norm hc.norm n

theorem moment {W : ℝ → ℂ} (hW : Integrable W) (hc : Continuous W) (n : ℕ) (x : ℝ) :
    (∫ u in Iic x, ‖W u‖*(pastMass W u)^n) = (pastMass W x)^(n+1)/(n+1:ℕ) := by
  simpa only [pastMass,abs_of_nonneg (norm_nonneg _)] using
    GreenKernel.Volt.massMoment hW.norm hc.norm n x

theorem partial_atBot {W : ℝ → ℂ} (hW : Integrable W) :
    Tendsto (pastMass W) atBot (𝓝 0) := GreenKernel.Volt.partialMass_atBot hW.norm

theorem operator_control {z : ℂ} {A : ℝ} {W f : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hA : 0 ≤ A) (hW : Integrable W)
    (hf : Continuous f) (hb : ∀ u, ‖f u‖ ≤ A) :
    (∀ x, Integrable (fun u => complexHorizonKernel z x u*W u*f u) ∧
      ‖∫ u, complexHorizonKernel z x u*W u*f u‖ ≤ (A/‖z‖)*mass W) ∧
    Continuous (fun x => ∫ u, complexHorizonKernel z x u*W u*f u) := by
  have hm (x : ℝ) : AEStronglyMeasurable (fun u => complexHorizonKernel z x u*W u*f u) :=
    (((complex_horizon_kernel_continuous_right z x).aestronglyMeasurable.mul
      hW.aestronglyMeasurable).mul hf.aestronglyMeasurable)
  have hbound (x u : ℝ) : ‖complexHorizonKernel z x u*W u*f u‖ ≤ (A/‖z‖)*‖W u‖ := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ((1/‖z‖)*‖W u‖)*A := mul_le_mul
        (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hz hz0 x u) (norm_nonneg _))
        (hb u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hmajor : Integrable (fun u => (A/‖z‖)*‖W u‖) := hW.norm.const_mul _
  have hi (x : ℝ) : Integrable (fun u => complexHorizonKernel z x u*W u*f u) :=
    hmajor.mono' (hm x) (Eventually.of_forall (hbound x))
  constructor
  · intro x
    refine ⟨hi x,?_⟩
    calc
      _ ≤ ∫ u, ‖complexHorizonKernel z x u*W u*f u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, (A/‖z‖)*‖W u‖ := integral_mono (hi x).norm hmajor (hbound x)
      _ = _ := integral_const_mul _ _
  · apply continuous_of_dominated hm (fun x => Eventually.of_forall (hbound x)) hmajor
    exact Eventually.of_forall (fun u => (complex_horizon_kernel_continuous_left z u).mul continuous_const |>.mul continuous_const)

noncomputable def term (W : ℝ → ℂ) (z : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | n+1 => fun x => ∫ u, complexHorizonKernel z x u*W u*term W z n u

theorem term_control {z : ℂ} {W : ℝ → ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0)
    (hW : Integrable W) : ∀ n, Continuous (term W z n) ∧
      ∀ x, ‖term W z n x‖ ≤ (mass W/‖z‖)^n := by
  intro n
  induction n with
  | zero => constructor; exact continuous_const; intro x; simp [term]
  | succ n ih =>
    have hm := mass_nonneg W
    have hc := operator_control hz hz0 (show 0 ≤ (mass W/‖z‖)^n by positivity) hW ih.1 ih.2
    refine ⟨hc.2,fun x => ?_⟩
    apply (hc.1 x).2.trans_eq
    rw [pow_succ]
    ring

theorem term_integrable {z : ℂ} {W : ℝ → ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0)
    (hW : Integrable W) (n : ℕ) (x : ℝ) :
    Integrable (fun u => complexHorizonKernel z x u*W u*term W z n u) :=
  ((operator_control hz hz0
    (show 0 ≤ (mass W/‖z‖)^n by have := mass_nonneg W; positivity) hW
    (term_control hz hz0 hW n).1 (term_control hz hz0 hW n).2).1 x).1

end RWZ.ExteriorJost
