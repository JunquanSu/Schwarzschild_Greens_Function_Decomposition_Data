import RWZ.GreenKernel
import RWZ.Born

/-! Exact, non-vacuous controls for the classical kernel module.
The final Born identity here is ONLY for the zero potential.
-/
namespace RWZ.GreenKernel.Controls
open Set Filter
open scoped Topology

@[simp] theorem realCast_deriv :
    deriv (fun x : ℝ => (x : ℂ)) = (fun _ => (1 : ℂ)) := by
  funext x
  exact (Complex.ofRealCLM.hasDerivAt (x := x)).deriv

noncomputable def constantSolution : ClassicalSolution (fun _ => 0) where
  value := fun _ => 1
  regularity := contDiff_const
  equation := by intro x; simp

noncomputable def linearSolution : ClassicalSolution (fun _ => 0) where
  value := fun x => (x : ℂ)
  regularity := Complex.ofRealCLM.contDiff
  equation := by intro x; simp

theorem linear_denominator :
    denominator constantSolution linearSolution = 1 := by
  simp [denominator, wronskianAt, RWZ.wronskian, constantSolution, linearSolution]

/-- Exact control of the actual min/max kernel, not just its jump numerator. -/
theorem linear_kernel (x y : ℝ) :
    radialKernel constantSolution linearSolution x y = ((max x y : ℝ) : ℂ) := by
  unfold radialKernel
  rw [linear_denominator]
  simp [kernel, constantSolution, linearSolution]

theorem linear_unit_jump (y : ℝ) :
    derivWithin (fun x => radialKernel constantSolution linearSolution x y) (Ici y) y -
      derivWithin (fun x => radialKernel constantSolution linearSolution x y) (Iic y) y =
        1 :=
  radialKernel_derivative_jump constantSolution linearSolution
    (by rw [linear_denominator]; norm_num) y

/-- A sign-mutated W=-1 gives -1, rather than the required +1. -/
theorem wrong_sign_jump (y : ℝ) :
    derivWithin (fun x => kernel constantSolution.value linearSolution.value (-1) x y)
        (Ici y) y -
      derivWithin (fun x => kernel constantSolution.value linearSolution.value (-1) x y)
        (Iic y) y = -1 := by
  simpa only [linear_denominator] using
    reversed_denominator_derivative_jump constantSolution linearSolution
      (by rw [linear_denominator]; norm_num) y

theorem wrong_sign_rejects_positive_jump (y : ℝ) :
    derivWithin (fun x => kernel constantSolution.value linearSolution.value (-1) x y)
        (Ici y) y -
      derivWithin (fun x => kernel constantSolution.value linearSolution.value (-1) x y)
        (Iic y) y ≠ 1 := by
  rw [wrong_sign_jump]
  norm_num

/-- The zero-potential plane-wave quotient equals the existing free kernel. -/
theorem plane_wave_kernel_eq_free (k : ℂ) (x y : ℝ) :
    kernel (fun z => Complex.exp (-Complex.I * k * (z : ℂ)))
      (fun z => Complex.exp (Complex.I * k * (z : ℂ)))
      (2 * Complex.I * k) x y = RWZ.freeKernel k x y := by
  unfold kernel RWZ.freeKernel
  rw [← Complex.exp_add]
  congr 2
  have habs : ((max x y : ℝ) : ℂ) - ((min x y : ℝ) : ℂ) = (|x-y| : ℝ) := by
    rw [← Complex.ofReal_sub, max_sub_min_eq_abs']
  calc
    _ = Complex.I * k * (((max x y : ℝ) : ℂ) - ((min x y : ℝ) : ℂ)) := by ring
    _ = _ := by rw [habs]

theorem zero_born_term_succ (k : ℂ) (y : ℝ) (n : ℕ) (x : ℝ) :
    RWZ.bornTerm (fun _ => 0) k y (n+1) x = 0 := by
  simp [RWZ.bornTerm]

/-- Actual identification with the pre-existing Born sum, restricted to V=0. -/
theorem zero_born_sum_eq_free (k : ℂ) (x y : ℝ) :
    (∑' n, RWZ.bornTerm (fun _ => 0) k y n x) = RWZ.freeKernel k x y := by
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact zero_born_term_succ k y n x

theorem plane_wave_kernel_eq_zero_born_sum (k : ℂ) (x y : ℝ) :
    kernel (fun z => Complex.exp (-Complex.I * k * (z : ℂ)))
      (fun z => Complex.exp (Complex.I * k * (z : ℂ)))
      (2 * Complex.I * k) x y =
        ∑' n, RWZ.bornTerm (fun _ => 0) k y n x := by
  rw [plane_wave_kernel_eq_free, zero_born_sum_eq_free]

end RWZ.GreenKernel.Controls

#print axioms RWZ.GreenKernel.radialKernel_continuous
#print axioms RWZ.GreenKernel.radialKernel_derivative_jump
#print axioms RWZ.GreenKernel.radialKernel_frequency_ode
#print axioms RWZ.GreenKernel.radialKernel_reciprocity
#print axioms RWZ.GreenKernel.Controls.wrong_sign_rejects_positive_jump
#print axioms RWZ.GreenKernel.Controls.plane_wave_kernel_eq_zero_born_sum
