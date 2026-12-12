import RWZ.SpectralContourCompletionBromwich

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem upper_full_kernel_large_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {s : ℂ} (hs : 0<s.re) (hR : 1≤‖s‖)
    (hQ : potentialMass (physicalPotential p ell)≤‖s‖) (X Y : ℝ) :
    ‖upperPhysicalKernel p ell hell s hs X Y‖≤
      (1+potentialMass (physicalPotential p ell))/(2*‖s‖) := by
  let Q := potentialMass (physicalPotential p ell)
  have hQ0 : 0≤Q := integral_nonneg (fun x => abs_nonneg _)
  have hn : 0<‖s‖ := by linarith
  have he : Real.exp (-s.re*|X-Y|)≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  have hrem := RetardedInverse.actual_upper_remainder_quadratic p ell hell hs hQ X Y
  have hr : ‖upperPhysicalKernel p ell hell s hs X Y-freeKernel (I*s) X Y‖≤Q/(2*‖s‖) := by
    calc
      _≤Q/(2*‖s‖^2) := hrem.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hQ0 he) (by positivity))
      _≤Q/(2*‖s‖) := div_le_div_of_nonneg_left hQ0 (by positivity) (by nlinarith)
  have hf : ‖freeKernel (I*s) X Y‖≤1/(2*‖s‖) := by
    rw [free_kernel_norm]
    simp only [Complex.I_mul_im,norm_mul,Complex.norm_I,one_mul]
    exact div_le_div_of_nonneg_right he (by positivity)
  calc
    _≤‖upperPhysicalKernel p ell hell s hs X Y-freeKernel (I*s) X Y‖+‖freeKernel (I*s) X Y‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (upperPhysicalKernel p ell hell s hs X Y-freeKernel (I*s) X Y) (freeKernel (I*s) X Y)
    _≤Q/(2*‖s‖)+1/(2*‖s‖) := add_le_add hr hf
    _=_ := by dsimp [Q];ring

theorem upper_end_point_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y c : ℝ) {R x y : ℝ} (hR : 1≤R)
    (hQ : potentialMass (physicalPotential p ell)≤R)
    (hx : |x|=R) (hy : 0<y) (hyc : y≤c) :
    ‖I*upperIntegrand p ell hell T X Y (point 1 x y)‖≤
      (Real.exp (c*|T|)*(1+potentialMass (physicalPotential p ell))/2)/R := by
  let k := point 1 x y
  let s := -I*k
  have hs : 0<s.re := by simpa [s,k,point,Complex.mul_re,Complex.mul_im] using hy
  have hn : R≤‖s‖ := by
    have hh : |s.im|=R := by simpa [s,k,point,Complex.mul_im,Complex.mul_re,abs_neg] using hx
    exact hh ▸ Complex.abs_im_le_norm s
  have hbound := upper_full_kernel_large_bound p ell hell hs (hR.trans hn) (hQ.trans hn) X Y
  have hC : 0≤1+potentialMass (physicalPotential p ell) := by
    have hh : 0≤potentialMass (physicalPotential p ell) := integral_nonneg (fun z => abs_nonneg _)
    linarith
  have hkernel : ‖upperPhysicalKernel p ell hell s hs X Y‖≤
      (1+potentialMass (physicalPotential p ell))/(2*R) :=
    hbound.trans (div_le_div_of_nonneg_left hC (by positivity) (by linarith))
  have hphase : ‖Complex.exp (-I*k*(T:ℂ))‖≤Real.exp (c*|T|) := by
    rw [Complex.norm_exp]
    have he : (-I*k*(T:ℂ)).re=y*T := by simp [k,point,Complex.mul_re,Complex.mul_im]
    rw [he]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self T) hy.le).trans
      (mul_le_mul_of_nonneg_right hyc (abs_nonneg T)))
  have heq : upperIntegrand p ell hell T X Y k=
      Complex.exp (-I*k*(T:ℂ))*upperPhysicalKernel p ell hell s hs X Y := by
    rw [actual_upper_integrand_eq p ell hell T X Y (by simpa [k,point] using hy)]
    unfold integrand
    rw [bank_kernel_upper p ell hell 1 hs X Y]
  change ‖I*upperIntegrand p ell hell T X Y k‖≤_
  rw [heq,norm_mul,Complex.norm_I,one_mul,norm_mul]
  exact (mul_le_mul hphase hkernel (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

end RWZ.SpectralContourCompletion
