import RWZ.RetardedInverse

namespace RWZ.RetardedInverse
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem actual_ell2_Bromwich_L1 :
    ∃ B : ℝ, 0<B ∧ Integrable (lineRemainder .axial 2 (by decide) 1 (by norm_num) 3 (-2)) ∧
      ∀ ξ : ℝ, ‖lineRemainder .axial 2 (by decide) 1 (by norm_num) 3 (-2) ξ‖≤B/(1+ξ^2) :=
  actual_line_remainder_L1 .axial 2 (by decide) 1 (by norm_num) 3 (-2)

theorem actual_Z32_continuous_remainder :
    Continuous (remainderIFT .polar 32 (by decide) 1 (by norm_num) (-3) (-7)) :=
  actual_remainder_IFT_continuous .polar 32 (by decide) 1 (by norm_num) (-3) (-7)

theorem free_Laplace_sign_control : freeKernel (Complex.I*(1:ℂ)) 0 0=(-1/2:ℂ) := by
  norm_num [freeKernel,←mul_assoc]

theorem free_factor_two_control : freeKernel (Complex.I*(1:ℂ)) 0 0≠(-1:ℂ) := by
  rw [free_Laplace_sign_control]
  norm_num

theorem Bromwich_frequency_real_control (c ξ : ℝ) : (Complex.I*lineS c ξ).re=ξ := by
  simp [lineS,Complex.mul_re,Complex.mul_im]

theorem reciprocal_tail_is_not_L1 :
    ¬IntegrableOn (fun x : ℝ=>x^(-1:ℝ)) (Ioi (1:ℝ)) := by
  rw [integrableOn_Ioi_rpow_iff (by norm_num : (0:ℝ)<1)]
  norm_num

theorem quadratic_tail_is_L1 : Integrable (fun ξ : ℝ=>(1+ξ^2)⁻¹) :=
  integrable_inv_one_add_sq

end RWZ.RetardedInverse
