import RWZ.NIAGlobalLimits

namespace RWZ.NIAGlobal.Controls
open Set Filter Complex MeasureTheory
open scoped Topology

theorem actual_late_both (p : Parity) :
    IntegrableOn (NIAHighFrequency.rawTimeDensity p 2 (by decide) · 1 2 4) (Ioi 0) :=
  actual_full_NIA_integrable p 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num [NIAHighFrequency.spatialBudget])

theorem actual_earlier_both (p : Parity) :
    ¬∃l : ℂ,Tendsto (fun R : ℝ=>∫v in (0:ℝ)..R,NIAHighFrequency.rawTimeDensity p 2 (by decide) v 1 2 2)
      atTop (𝓝 l) :=
  actual_full_NIA_earlier_not_improper p 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num [NIAHighFrequency.spatialBudget])

theorem actual_AS_jump_both (p : Parity) : AnalyticAt ℂ (asJump p 2 (-4) (-10)) (waeAS 2) :=
  actual_AS_jump_analytic p 2 (by decide) (-4) (-10)

theorem actual_AS_residue_retained : waeZResidue 2 (-4) (-10)≠0 :=
  wae_polar_residue_nonzero 2 (by decide) (-4) (-10)

theorem correct_inverse_normalization :
    (2*(Real.pi:ℂ)*I)/(2*(Real.pi:ℂ)*I)=1 := by
  apply div_self
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

theorem wrong_inverse_normalization_rejected :
    (2*(Real.pi:ℂ)*I)/(2*(Real.pi:ℂ)*I)≠ -1 := by
  rw [correct_inverse_normalization]
  norm_num

theorem synthetic_common_pole_difference (z : ℂ) :
    (3/z+5+z)-(3/z+7-2*z)=3*z-2 := by ring

theorem synthetic_sum_has_pole (z : ℂ) (hz : z≠0) :
    z*((3/z+5+z)+(3/z+7-2*z))=6+12*z-z^2 := by
  field_simp [hz]
  <;> ring

theorem wrong_difference_is_sum_rejected :
    (3/(1:ℂ)+5+1)-(3/(1:ℂ)+7-2*1)≠
      (3/(1:ℂ)+5+1)+(3/(1:ℂ)+7-2*1) := by norm_num

end RWZ.NIAGlobal.Controls
