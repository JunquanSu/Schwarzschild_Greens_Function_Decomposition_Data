import RWZ.ExteriorJostSeries

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem envelope_uniform_bound {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    ‖envelope W s X‖ ≤ Real.exp (mass W/‖s‖) :=
  ((envelope_control hs hs0 hW hc).2 X).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (partial_le hW X) (norm_nonneg _)))

theorem envelope_equation {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    envelope W s X = 1+∫ u,
      complexHorizonKernel s X u*(W u:ℂ)*envelope W s u := by
  let F : ℕ → ℝ → ℂ := fun n u => complexHorizonKernel s X u*(W u:ℂ)*term W s n u
  have hi (n : ℕ) : Integrable (F n) := term_integrable hs hs0 hW n X
  have hb (n : ℕ) : (∫ u, ‖F n u‖) ≤
      (mass W/‖s‖)^(n+1)/((n+1).factorial:ℝ) := by
    apply ((factorial_control hs hs0 hW hc n).2 X).trans
    rw [←div_div,←div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (div_nonneg (partial_nonneg W X) (norm_nonneg _))
      (div_le_div_of_nonneg_right (partial_le hW X) (norm_nonneg _)) (n+1)
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _)) hb
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (mass W/‖s‖)))
  have hswap := integral_tsum_of_summable_integral_norm hi hsum
  have hseries := envelope_summable hs hs0 hW hc X
  unfold envelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑' n, ∫ u, F n u) = _
  rw [hswap]
  simp only [F,tsum_mul_left]

theorem envelope_equation_Iic {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    envelope W s X = 1+(1/(2*s))*∫ u in Iic X,
      (1-Complex.exp (-2*s*(X-u:ℝ)))*(W u:ℂ)*envelope W s u := by
  rw [envelope_equation hs hs0 hW hc X]
  congr 1
  have he : (∫ u in Iic X, complexHorizonKernel s X u*(W u:ℂ)*envelope W s u) =
      ∫ u, complexHorizonKernel s X u*(W u:ℂ)*envelope W s u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [complex_horizon_kernel_right s (le_of_lt (lt_of_not_ge hu))]
      ring)
  rw [←he,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  rw [complex_horizon_kernel_left s hu]
  ring

theorem envelope_integrand_integrable {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    Integrable (fun u => complexHorizonKernel s X u*(W u:ℂ)*envelope W s u) :=
  ((operator_control hs hs0 (Real.exp_pos _).le hW
    (envelope_control hs hs0 hW hc).1 (envelope_uniform_bound hs hs0 hW hc)).1 X).1

theorem envelope_error {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    ‖envelope W s X-1‖ ≤
      (Real.exp (mass W/‖s‖)/‖s‖)*pastMass W X := by
  let A := Real.exp (mass W/‖s‖)
  have hi := envelope_integrand_integrable hs hs0 hW hc X
  have hb (u : ℝ) :
      ‖complexHorizonKernel s X u*(W u:ℂ)*envelope W s u‖ ≤ (A/‖s‖)*‖W u‖ := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ((1/‖s‖)*‖W u‖)*A := mul_le_mul
        (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hs hs0 X u) (norm_nonneg _))
        (envelope_uniform_bound hs hs0 hW hc u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [envelope_equation hs hs0 hW hc X,add_sub_cancel_left]
  have he : (∫ u in Iic X, complexHorizonKernel s X u*(W u:ℂ)*envelope W s u) =
      ∫ u, complexHorizonKernel s X u*(W u:ℂ)*envelope W s u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [complex_horizon_kernel_right s (le_of_lt (lt_of_not_ge hu))]
      ring)
  rw [←he]
  calc
    _ ≤ ∫ u in Iic X,
        ‖complexHorizonKernel s X u*(W u:ℂ)*envelope W s u‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic X, (A/‖s‖)*‖W u‖ :=
      integral_mono_ae hi.norm.integrableOn (hW.norm.const_mul _).integrableOn
        (Eventually.of_forall hb)
    _ = _ := by
      rw [integral_const_mul]
      simp only [pastMass,GreenKernel.Volt.partialMass,abs_of_nonneg (norm_nonneg _)]
      rfl

theorem envelope_atBot {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Tendsto (envelope W s) atBot (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (partial_atBot hW).const_mul (Real.exp (mass W/‖s‖)/‖s‖)
  simp only [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg _))
    (Eventually.of_forall (envelope_error hs hs0 hW hc)) ht

noncomputable def wave (W : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z*(x:ℂ))*envelope W z x

theorem in_unit_boundary {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Tendsto (fun X => wave W s X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) := by
  have he : (fun X => wave W s X/Complex.exp (s*(X:ℂ))) =
      envelope W s := by
    funext X
    unfold wave
    field_simp
  rw [he]
  exact envelope_atBot hs hs0 hW hc

end RWZ.ExteriorJost
