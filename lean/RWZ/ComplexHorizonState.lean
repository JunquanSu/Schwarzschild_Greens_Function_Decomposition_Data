import RWZ.ComplexHorizonFamily
import Mathlib.Analysis.Complex.RealDeriv

namespace RWZ
open Set MeasureTheory Filter intervalIntegral
open scoped Topology

theorem complex_iic_primitive_derivative {g : ℝ → ℂ} (hg : Continuous g)
    (hi : ∀ X, IntegrableOn g (Iic X)) (X : ℝ) :
    HasDerivAt (fun Y => ∫ u in Iic Y, g u) (g X) X := by
  have he : (fun Y => ∫ u in Iic Y, g u) =
      (fun Y => (∫ u in Iic X, g u)+(∫ u in X..Y, g u)) := by
    funext Y
    have h := integral_Iic_sub_Iic (hi X) (hi Y)
    exact (sub_eq_iff_eq_add'.mp h)
  rw [he]
  exact ((hg.integral_hasStrictDerivAt X X).hasDerivAt).const_add _

noncomputable def complexHorizonDensity (V : ℝ → ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  (V u:ℂ)*complexHorizonEnvelope V z u
noncomputable def complexHorizonFlux (V : ℝ → ℝ) (z : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (-2*z*(X:ℂ))*∫ u in Iic X, Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u

theorem complex_horizon_density_integrable {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) : Integrable (complexHorizonDensity V z) := by
  have hc := complex_horizon_envelope_control hz hz0 hV hs
  have hvC : Integrable (fun u => (V u:ℂ)) := Complex.ofRealCLM.integrable_comp hV
  simpa [complexHorizonDensity,mul_comm] using
    hvC.bdd_mul hc.1.aestronglyMeasurable ⟨_,hc.2⟩

theorem complex_horizon_density_continuous {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) :
    Continuous (complexHorizonDensity V z) :=
  (Complex.continuous_ofReal.comp hVc).mul (complex_horizon_envelope_control hz hz0 hV hs).1

theorem complex_horizon_weighted_density_integrable {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (X : ℝ) :
    IntegrableOn (fun u : ℝ => Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u) (Iic X) := by
  have hq := complex_horizon_density_integrable hz hz0 hV hs
  apply (hq.norm.integrableOn.const_mul (Real.exp (2*z.re*X))).mono'
    (((by fun_prop : Continuous (fun u : ℝ => Complex.exp (2*z*(u:ℂ)))).aestronglyMeasurable).mul hq.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  change ‖Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u‖ ≤ _
  rw [norm_mul,Complex.norm_exp]
  have hexp : (2*z*(u:ℂ)).re = 2*z.re*u := by simp [Complex.mul_re]
  rw [hexp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by positivity))) (norm_nonneg _)

theorem complex_horizon_envelope_split {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (X : ℝ) :
    complexHorizonEnvelope V z X = 1+(1/(2*z))*((∫ u in Iic X, complexHorizonDensity V z u)-
      Complex.exp (-2*z*(X:ℂ))*(∫ u in Iic X, Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)) := by
  rw [complex_horizon_envelope_equation_Iic hz hz0 hV hs X]
  congr 2
  have he : (fun u => (1-Complex.exp (-2*z*(X-u:ℝ)))*(V u:ℂ)*complexHorizonEnvelope V z u) =
      (fun u => complexHorizonDensity V z u-Complex.exp (-2*z*(X:ℂ))*(Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)) := by
    funext u
    have hh : Complex.exp (-2*z*(X-u:ℝ)) = Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(u:ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hh]
    unfold complexHorizonDensity
    ring
  rw [he,MeasureTheory.integral_sub (complex_horizon_density_integrable hz hz0 hV hs).integrableOn
    ((complex_horizon_weighted_density_integrable hz hz0 hV hs X).const_mul _),MeasureTheory.integral_const_mul]

theorem complex_horizon_exp_derivative (a : ℂ) (X : ℝ) :
    HasDerivAt (fun Y : ℝ => Complex.exp (a*(Y:ℂ))) (Complex.exp (a*(X:ℂ))*a) X := by
  have hh := ((Complex.hasDerivAt_exp (a*(X:ℂ))).comp (X:ℂ) ((hasDerivAt_id (X:ℂ)).const_mul a)).comp_ofReal
  simpa using hh

theorem complex_horizon_flux_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (complexHorizonFlux V z)
      (complexHorizonDensity V z X-2*z*complexHorizonFlux V z X) X := by
  have hq := complex_horizon_density_continuous hz hz0 hV hs hVc
  have hL := complex_iic_primitive_derivative
    (g := fun u => Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)
    (by fun_prop) (complex_horizon_weighted_density_integrable hz hz0 hV hs) X
  have hE := complex_horizon_exp_derivative (-2*z) X
  have hd := hE.mul hL
  have hcancel : Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]
    convert Complex.exp_zero using 1 <;> congr 1 <;> ring
  convert hd using 1
  dsimp [complexHorizonFlux]
  simp only [←mul_assoc, hcancel, one_mul]
  ring

theorem complex_horizon_envelope_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (complexHorizonEnvelope V z) (complexHorizonFlux V z X) X := by
  have hq := complex_horizon_density_continuous hz hz0 hV hs hVc
  have hJ := complex_iic_primitive_derivative hq (fun Y => (complex_horizon_density_integrable hz hz0 hV hs).integrableOn) X
  have hL := complex_iic_primitive_derivative
    (g := fun u => Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)
    (by fun_prop) (complex_horizon_weighted_density_integrable hz hz0 hV hs) X
  have hE := complex_horizon_exp_derivative (-2*z) X
  have hd := ((hJ.sub (hE.mul hL)).const_mul (1/(2*z))).const_add 1
  have hrep : complexHorizonEnvelope V z = (fun Y => 1+(1/(2*z))*((∫ u in Iic Y, complexHorizonDensity V z u)-
      Complex.exp (-2*z*(Y:ℂ))*(∫ u in Iic Y, Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u))) := by
    funext Y
    exact complex_horizon_envelope_split hz hz0 hV hs Y
  have hcancel : Complex.exp (-2*z*(X:ℂ))*Complex.exp (2*z*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]
    convert Complex.exp_zero using 1 <;> congr 1 <;> ring
  have ha : complexHorizonDensity V z X-
      (Complex.exp (-2*z*(X:ℂ))*(-2*z)*(∫ u in Iic X, Complex.exp (2*z*(u:ℂ))*complexHorizonDensity V z u)+
       Complex.exp (-2*z*(X:ℂ))*(Complex.exp (2*z*(X:ℂ))*complexHorizonDensity V z X)) =
        (2*z)*complexHorizonFlux V z X := by
    unfold complexHorizonFlux
    simp only [←mul_assoc, hcancel, one_mul]
    ring
  rw [hrep]
  convert hd using 1
  dsimp
  rw [ha]
  field_simp

noncomputable def complexHorizonINprime (V : ℝ → ℝ) (z : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (z*(X:ℂ))*(z*complexHorizonEnvelope V z X+complexHorizonFlux V z X)

theorem complex_horizon_in_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (complexHorizonIN V z) (complexHorizonINprime V z X) X := by
  have hd := (complex_horizon_exp_derivative z X).mul (complex_horizon_envelope_derivative hz hz0 hV hs hVc X)
  convert hd using 1
  dsimp [complexHorizonINprime]
  ring

theorem complex_horizon_in_second_derivative {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (deriv (complexHorizonIN V z))
      ((z^2+(V X:ℂ))*complexHorizonIN V z X) X := by
  have hE := complex_horizon_exp_derivative z X
  have hF := complex_horizon_envelope_derivative hz hz0 hV hs hVc X
  have hG := complex_horizon_flux_derivative hz hz0 hV hs hVc X
  have hd := hE.mul ((hF.const_mul z).add hG)
  have he : deriv (complexHorizonIN V z) = complexHorizonINprime V z := by
    funext Y
    exact (complex_horizon_in_derivative hz hz0 hV hs hVc Y).deriv
  rw [he]
  convert hd using 1
  dsimp [complexHorizonIN,complexHorizonINprime,complexHorizonDensity]
  ring
end RWZ
