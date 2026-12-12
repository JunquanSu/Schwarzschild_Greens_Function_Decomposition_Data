import RWZ.GreenKernelVolterraSeries

namespace RWZ.GreenKernel.Volt
open Set Filter MeasureTheory
open scoped Topology

theorem envelope_uniform_bound {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    ‖complexHorizonEnvelope V s X‖ ≤ Real.exp (potentialMass V/‖s‖) :=
  ((envelope_control hs hs0 hV hVc).2 X).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (partialMass_le hV X) (norm_nonneg _)))

theorem envelope_equation {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    complexHorizonEnvelope V s X = 1+∫ u,
      complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u := by
  let F : ℕ → ℝ → ℂ := fun n u => complexHorizonKernel s X u*(V u:ℂ)*complexHorizonTerm V s n u
  have hi (n : ℕ) : Integrable (F n) := term_integrand_integrable hs hs0 hV n X
  have hb (n : ℕ) : (∫ u, ‖F n u‖) ≤
      (potentialMass V/‖s‖)^(n+1)/((n+1).factorial:ℝ) := by
    apply ((factorial_control hs hs0 hV hVc n).2 X).trans
    rw [←div_div,←div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (div_nonneg (partialMass_nonneg V X) (norm_nonneg _))
      (div_le_div_of_nonneg_right (partialMass_le hV X) (norm_nonneg _)) (n+1)
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _)) hb
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (potentialMass V/‖s‖)))
  have hswap := integral_tsum_of_summable_integral_norm hi hsum
  have hseries := envelope_summable hs hs0 hV hVc X
  unfold complexHorizonEnvelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑' n, ∫ u, F n u) = _
  rw [hswap]
  simp only [F,tsum_mul_left]

theorem envelope_equation_Iic {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    complexHorizonEnvelope V s X = 1+(1/(2*s))*∫ u in Iic X,
      (1-Complex.exp (-2*s*(X-u:ℝ)))*(V u:ℂ)*complexHorizonEnvelope V s u := by
  rw [envelope_equation hs hs0 hV hVc X]
  congr 1
  have he : (∫ u in Iic X, complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u) =
      ∫ u, complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [complex_horizon_kernel_right s (le_of_lt (lt_of_not_ge hu))]
      ring)
  rw [←he,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  rw [complex_horizon_kernel_left s hu]
  ring

theorem envelope_integrand_integrable {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    Integrable (fun u => complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u) :=
  ((complex_horizon_operator_control hs hs0 (Real.exp_pos _).le hV
    (envelope_control hs hs0 hV hVc).1 (envelope_uniform_bound hs hs0 hV hVc)).1 X).1

theorem envelope_error {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    ‖complexHorizonEnvelope V s X-1‖ ≤
      (Real.exp (potentialMass V/‖s‖)/‖s‖)*partialMass V X := by
  let A := Real.exp (potentialMass V/‖s‖)
  have hi := envelope_integrand_integrable hs hs0 hV hVc X
  have hb (u : ℝ) :
      ‖complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u‖ ≤ (A/‖s‖)*|V u| := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ ((1/‖s‖)*|V u|)*A := mul_le_mul
        (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hs hs0 X u) (abs_nonneg _))
        (envelope_uniform_bound hs hs0 hV hVc u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [envelope_equation hs hs0 hV hVc X,add_sub_cancel_left]
  have he : (∫ u in Iic X, complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u) =
      ∫ u, complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [complex_horizon_kernel_right s (le_of_lt (lt_of_not_ge hu))]
      ring)
  rw [←he]
  calc
    _ ≤ ∫ u in Iic X,
        ‖complexHorizonKernel s X u*(V u:ℂ)*complexHorizonEnvelope V s u‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic X, (A/‖s‖)*|V u| :=
      integral_mono_ae hi.norm.integrableOn (hV.abs.const_mul _).integrableOn
        (Eventually.of_forall hb)
    _ = _ := integral_const_mul _ _

theorem envelope_atBot {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (complexHorizonEnvelope V s) atBot (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (partialMass_atBot hV).const_mul (Real.exp (potentialMass V/‖s‖)/‖s‖)
  simp only [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg _))
    (Eventually.of_forall (envelope_error hs hs0 hV hVc)) ht

theorem in_unit_boundary {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (fun X => complexHorizonIN V s X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) := by
  have he : (fun X => complexHorizonIN V s X/Complex.exp (s*(X:ℂ))) =
      complexHorizonEnvelope V s := by
    funext X
    unfold complexHorizonIN
    field_simp
  rw [he]
  exact envelope_atBot hs hs0 hV hVc

end RWZ.GreenKernel.Volt

#print axioms RWZ.GreenKernel.Volt.envelope_equation
#print axioms RWZ.GreenKernel.Volt.in_unit_boundary
