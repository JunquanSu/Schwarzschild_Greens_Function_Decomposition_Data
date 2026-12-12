import RWZ.ExteriorJostEquation

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

noncomputable def density (W : ℝ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  W u*envelope W z u
noncomputable def flux (W : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-2*z*(x:ℂ))*∫ u in Iic x, Complex.exp (2*z*(u:ℂ))*density W z u
noncomputable def wavePrime (W : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z*(x:ℂ))*(z*envelope W z x+flux W z x)

theorem density_integrable {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Integrable (density W z) := by
  simpa [density,mul_comm] using
    hW.bdd_mul (envelope_control hz hz0 hW hc).1.aestronglyMeasurable
      ⟨_,envelope_uniform_bound hz hz0 hW hc⟩

theorem density_continuous {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Continuous (density W z) :=
  hc.mul (envelope_control hz hz0 hW hc).1

theorem weighted_density_integrable {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    IntegrableOn (fun u : ℝ => Complex.exp (2*z*(u:ℂ))*density W z u) (Iic X) := by
  have hq := density_integrable hz hz0 hW hc
  apply (hq.norm.integrableOn.const_mul (Real.exp (2*z.re*X))).mono'
    (((by fun_prop : Continuous (fun u : ℝ => Complex.exp (2*z*(u:ℂ)))).aestronglyMeasurable).mul
      hq.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  change ‖Complex.exp (2*z*(u:ℂ))*density W z u‖ ≤ _
  rw [norm_mul,Complex.norm_exp]
  have he : (2*z*(u:ℂ)).re = 2*z.re*u := by simp [Complex.mul_re]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by positivity))) (norm_nonneg _)

theorem envelope_split {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    envelope W z X = 1+(1/(2*z))*((∫ u in Iic X, density W z u)-
      Complex.exp (-2*z*(X:ℂ))*(∫ u in Iic X,
        Complex.exp (2*z*(u:ℂ))*density W z u)) := by
  rw [envelope_equation_Iic hz hz0 hW hc X]
  congr 2
  have he : (fun u => (1-Complex.exp (-2*z*(X-u:ℝ)))*(W u:ℂ)*envelope W z u) =
      (fun u => density W z u-Complex.exp (-2*z*(X:ℂ))*
        (Complex.exp (2*z*(u:ℂ))*density W z u)) := by
    funext u
    have hh : Complex.exp (-2*z*(X-u:ℝ)) =
        Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(u:ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hh]
    unfold density
    ring
  rw [he,integral_sub (density_integrable hz hz0 hW hc).integrableOn
    ((weighted_density_integrable hz hz0 hW hc X).const_mul _),integral_const_mul]

theorem flux_derivative {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    HasDerivAt (flux W z)
      (density W z X-2*z*flux W z X) X := by
  have hL := complex_iic_primitive_derivative
    (g:=fun u => Complex.exp (2*z*(u:ℂ))*density W z u)
    (by have := density_continuous hz hz0 hW hc; fun_prop)
    (weighted_density_integrable hz hz0 hW hc) X
  have hd := (complex_horizon_exp_derivative (-2*z) X).mul hL
  have hcancel : Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    ring
  convert hd using 1
  dsimp [flux]
  simp only [←mul_assoc,hcancel,one_mul]
  ring

theorem envelope_derivative {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    HasDerivAt (envelope W z) (flux W z X) X := by
  have hq := density_continuous hz hz0 hW hc
  have hJ := complex_iic_primitive_derivative hq
    (fun Y => (density_integrable hz hz0 hW hc).integrableOn) X
  have hL := complex_iic_primitive_derivative
    (g:=fun u => Complex.exp (2*z*(u:ℂ))*density W z u)
    (by fun_prop) (weighted_density_integrable hz hz0 hW hc) X
  have hE := complex_horizon_exp_derivative (-2*z) X
  have hd := ((hJ.sub (hE.mul hL)).const_mul (1/(2*z))).const_add 1
  have hrep : envelope W z =
      (fun Y => 1+(1/(2*z))*((∫ u in Iic Y, density W z u)-
        Complex.exp (-2*z*(Y:ℂ))*(∫ u in Iic Y,
          Complex.exp (2*z*(u:ℂ))*density W z u))) :=
    funext (envelope_split hz hz0 hW hc)
  have hcancel : Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    ring
  have ha : density W z X-
      (Complex.exp (-2*z*(X:ℂ))*(-2*z)*(∫ u in Iic X,
        Complex.exp (2*z*(u:ℂ))*density W z u)+
       Complex.exp (-2*z*(X:ℂ))*(Complex.exp (2*z*(X:ℂ))*density W z X)) =
        (2*z)*flux W z X := by
    unfold flux
    simp only [←mul_assoc,hcancel,one_mul]
    ring
  rw [hrep]
  convert hd using 1
  dsimp
  rw [ha]
  field_simp

theorem in_derivative {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    HasDerivAt (wave W z) (wavePrime W z X) X := by
  have hd := (complex_horizon_exp_derivative z X).mul (envelope_derivative hz hz0 hW hc X)
  convert hd using 1
  dsimp [wavePrime]
  ring

theorem in_second_derivative {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    HasDerivAt (deriv (wave W z))
      ((z^2+(W X:ℂ))*wave W z X) X := by
  have hE := complex_horizon_exp_derivative z X
  have hF := envelope_derivative hz hz0 hW hc X
  have hG := flux_derivative hz hz0 hW hc X
  have hd := hE.mul ((hF.const_mul z).add hG)
  have he : deriv (wave W z) = wavePrime W z :=
    funext (fun Y => (in_derivative hz hz0 hW hc Y).deriv)
  rw [he]
  convert hd using 1
  dsimp [wave,wavePrime,density]
  ring

theorem flux_integral (W : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    (∫ u in Iic x, Complex.exp (-2*z*(x-u:ℝ))*density W z u) = flux W z x := by
  unfold flux
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  have he : Complex.exp (-2*z*(x-u:ℝ)) =
      Complex.exp (-2*z*(x:ℂ))*Complex.exp (2*z*(u:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem flux_atBot {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Tendsto (flux W z) atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℂ := fun X => (Iic X).indicator
    (fun u => Complex.exp (-2*z*(X-u:ℝ))*density W z u)
  have hq := density_integrable hz hz0 hW hc
  have hm (X : ℝ) : AEStronglyMeasurable (F X) := by
    have he : Continuous (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))) := by fun_prop
    exact (he.aestronglyMeasurable.mul hq.aestronglyMeasurable).indicator measurableSet_Iic
  have hb (X u : ℝ) : ‖F X u‖ ≤ ‖density W z u‖ := by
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
  have ht := tendsto_integral_filter_of_dominated_convergence (fun u => ‖density W z u‖)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hb X)))
    hq.norm (Eventually.of_forall hl)
  simp only [integral_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun X => by
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,flux_integral])

theorem in_derivative_unit_boundary {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Tendsto (fun X => deriv (wave W z) X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1) := by
  have ht := (envelope_atBot hz hz0 hW hc).add ((flux_atBot hz hz0 hW hc).div_const z)
  simp only [zero_div,add_zero] at ht
  apply ht.congr'
  filter_upwards [] with X
  rw [(in_derivative hz hz0 hW hc X).deriv]
  unfold wavePrime
  field_simp
  ring

end RWZ.ExteriorJost
