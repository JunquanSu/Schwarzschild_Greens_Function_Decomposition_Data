import RWZ.GreenKernelVolterraEquation

/-! Classical state of the unchanged complexHorizonIN series throughout
Re(s)>=0, s!=0. These proofs reuse its existing density, flux and derivative
definitions with the new Volterra existence estimate.
-/
namespace RWZ.GreenKernel.Volt
open Set Filter MeasureTheory
open scoped Topology

theorem density_integrable {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Integrable (complexHorizonDensity V z) := by
  have hvC : Integrable (fun u => (V u:ℂ)) := Complex.ofRealCLM.integrable_comp hV
  simpa [complexHorizonDensity,mul_comm] using
    hvC.bdd_mul (envelope_control hz hz0 hV hVc).1.aestronglyMeasurable
      ⟨_,envelope_uniform_bound hz hz0 hV hVc⟩

theorem density_continuous {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Continuous (complexHorizonDensity V z) :=
  (Complex.continuous_ofReal.comp hVc).mul (envelope_control hz hz0 hV hVc).1

theorem weighted_density_integrable {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    IntegrableOn (fun u : ℝ => Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u) (Iic X) := by
  have hq := density_integrable hz hz0 hV hVc
  apply (hq.norm.integrableOn.const_mul (Real.exp (2*z.re*X))).mono'
    (((by fun_prop : Continuous (fun u : ℝ => Complex.exp (2*z*(u:ℂ)))).aestronglyMeasurable).mul
      hq.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  change ‖Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u‖ ≤ _
  rw [norm_mul,Complex.norm_exp]
  have he : (2*z*(u:ℂ)).re = 2*z.re*u := by simp [Complex.mul_re]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by positivity))) (norm_nonneg _)

theorem envelope_split {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    complexHorizonEnvelope V z X = 1+(1/(2*z))*((∫ u in Iic X, complexHorizonDensity V z u)-
      Complex.exp (-2*z*(X:ℂ))*(∫ u in Iic X,
        Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)) := by
  rw [envelope_equation_Iic hz hz0 hV hVc X]
  congr 2
  have he : (fun u => (1-Complex.exp (-2*z*(X-u:ℝ)))*(V u:ℂ)*complexHorizonEnvelope V z u) =
      (fun u => complexHorizonDensity V z u-Complex.exp (-2*z*(X:ℂ))*
        (Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)) := by
    funext u
    have hh : Complex.exp (-2*z*(X-u:ℝ)) =
        Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(u:ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hh]
    unfold complexHorizonDensity
    ring
  rw [he,integral_sub (density_integrable hz hz0 hV hVc).integrableOn
    ((weighted_density_integrable hz hz0 hV hVc X).const_mul _),integral_const_mul]

theorem flux_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (complexHorizonFlux V z)
      (complexHorizonDensity V z X-2*z*complexHorizonFlux V z X) X := by
  have hL := complex_iic_primitive_derivative
    (g:=fun u => Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)
    (by have := density_continuous hz hz0 hV hVc; fun_prop)
    (weighted_density_integrable hz hz0 hV hVc) X
  have hd := (complex_horizon_exp_derivative (-2*z) X).mul hL
  have hcancel : Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    ring
  convert hd using 1
  dsimp [complexHorizonFlux]
  simp only [←mul_assoc,hcancel,one_mul]
  ring

theorem envelope_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (complexHorizonEnvelope V z) (complexHorizonFlux V z X) X := by
  have hq := density_continuous hz hz0 hV hVc
  have hJ := complex_iic_primitive_derivative hq
    (fun Y => (density_integrable hz hz0 hV hVc).integrableOn) X
  have hL := complex_iic_primitive_derivative
    (g:=fun u => Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)
    (by fun_prop) (weighted_density_integrable hz hz0 hV hVc) X
  have hE := complex_horizon_exp_derivative (-2*z) X
  have hd := ((hJ.sub (hE.mul hL)).const_mul (1/(2*z))).const_add 1
  have hrep : complexHorizonEnvelope V z =
      (fun Y => 1+(1/(2*z))*((∫ u in Iic Y, complexHorizonDensity V z u)-
        Complex.exp (-2*z*(Y:ℂ))*(∫ u in Iic Y,
          Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u))) :=
    funext (envelope_split hz hz0 hV hVc)
  have hcancel : Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    ring
  have ha : complexHorizonDensity V z X-
      (Complex.exp (-2*z*(X:ℂ))*(-2*z)*(∫ u in Iic X,
        Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)+
       Complex.exp (-2*z*(X:ℂ))*(Complex.exp (2*z*(X:ℂ))*complexHorizonDensity V z X)) =
        (2*z)*complexHorizonFlux V z X := by
    unfold complexHorizonFlux
    simp only [←mul_assoc,hcancel,one_mul]
    ring
  rw [hrep]
  convert hd using 1
  dsimp
  rw [ha]
  field_simp

theorem in_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (complexHorizonIN V z) (complexHorizonINprime V z X) X := by
  have hd := (complex_horizon_exp_derivative z X).mul (envelope_derivative hz hz0 hV hVc X)
  convert hd using 1
  dsimp [complexHorizonINprime]
  ring

theorem in_second_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (deriv (complexHorizonIN V z))
      ((z^2+(V X:ℂ))*complexHorizonIN V z X) X := by
  have hE := complex_horizon_exp_derivative z X
  have hF := envelope_derivative hz hz0 hV hVc X
  have hG := flux_derivative hz hz0 hV hVc X
  have hd := hE.mul ((hF.const_mul z).add hG)
  have he : deriv (complexHorizonIN V z) = complexHorizonINprime V z :=
    funext (fun Y => (in_derivative hz hz0 hV hVc Y).deriv)
  rw [he]
  convert hd using 1
  dsimp [complexHorizonIN,complexHorizonINprime,complexHorizonDensity]
  ring

theorem flux_atBot {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (complexHorizonFlux V z) atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℂ := fun X => (Iic X).indicator
    (fun u => Complex.exp (-2*z*(X-u:ℝ))*complexHorizonDensity V z u)
  have hq := density_integrable hz hz0 hV hVc
  have hm (X : ℝ) : AEStronglyMeasurable (F X) := by
    have he : Continuous (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hb (X u : ℝ) : ‖F X u‖ ≤ ‖complexHorizonDensity V z u‖ := by
    dsimp [F]
    by_cases hu : u ∈ Iic X
    · rw [indicator_of_mem hu,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (complex_horizon_damping_bound hz (sub_nonneg.mpr hu))
    · rw [indicator_of_not_mem hu]
      simp
  have hl (u : ℝ) : Tendsto (fun X => F X u) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot u] with X hX
    exact (indicator_of_not_mem (show u ∉ Iic X from not_le.mpr hX) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence (fun u => ‖complexHorizonDensity V z u‖)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hb X)))
    hq.norm (Eventually.of_forall hl)
  simp only [integral_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun X => by
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,complex_horizon_flux_integral])

theorem in_derivative_unit_boundary {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (fun X => deriv (complexHorizonIN V z) X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1) := by
  have ht := (envelope_atBot hz hz0 hV hVc).add ((flux_atBot hz hz0 hV hVc).div_const z)
  simp only [zero_div,add_zero] at ht
  apply ht.congr'
  filter_upwards [] with X
  rw [(in_derivative hz hz0 hV hVc X).deriv]
  unfold complexHorizonINprime
  field_simp
  ring

end RWZ.GreenKernel.Volt

#print axioms RWZ.GreenKernel.Volt.in_second_derivative
#print axioms RWZ.GreenKernel.Volt.in_derivative_unit_boundary
