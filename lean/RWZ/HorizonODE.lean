import RWZ.HorizonEquation

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

/-- FTC on the actual half-line primitive, from ordinary local FTC and exact
half-line subtraction. No differentiation of an asymptotic error is used. -/
theorem iic_primitive_derivative {g : ℝ → ℝ} (hg : Continuous g)
    (hi : ∀ X, IntegrableOn g (Iic X)) (X : ℝ) :
    HasDerivAt (fun Y => ∫ u in Iic Y, g u) (g X) X := by
  have he : (fun Y => ∫ u in Iic Y, g u) =
      (fun Y => (∫ u in Iic X, g u)+(∫ u in X..Y, g u)) := by
    funext Y
    have h := integral_Iic_sub_Iic (hi X) (hi Y)
    linarith
  rw [he]
  exact ((hg.integral_hasStrictDerivAt X X).hasDerivAt).const_add _

noncomputable def horizonDensity (V : ℝ → ℝ) (ν u : ℝ) : ℝ := V u*horizonEnvelope V ν u
noncomputable def horizonFlux (V : ℝ → ℝ) (ν X : ℝ) : ℝ :=
  exp (-ν*X)*∫ u in Iic X, exp (ν*u)*horizonDensity V ν u

theorem horizon_density_integrable {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) : Integrable (horizonDensity V ν) := by
  have hc := horizon_envelope_control hν hV hpos hsmall
  have hb (u : ℝ) : ‖horizonEnvelope V ν u‖ ≤ (1-potentialMass V/ν)⁻¹ := by
    rw [Real.norm_of_nonneg (by linarith [(hc.2 u).1])]
    exact (hc.2 u).2
  simpa [horizonDensity,mul_comm] using hV.bdd_mul hc.1.aestronglyMeasurable ⟨_,hb⟩

theorem horizon_weighted_density_integrable {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (X : ℝ) :
    IntegrableOn (fun u => exp (ν*u)*horizonDensity V ν u) (Iic X) := by
  have hq := horizon_density_integrable hν hV hpos hsmall
  apply (hq.abs.integrableOn.const_mul (exp (ν*X))).mono'
    ((continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hq.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  change ‖exp (ν*u)*horizonDensity V ν u‖ ≤ exp (ν*X)*|horizonDensity V ν u|
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hν.le)) (abs_nonneg _)

/-- Split the exact Volterra equation into differentiable half-line primitives. -/
theorem horizon_envelope_split {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (X : ℝ) :
    horizonEnvelope V ν X = 1+(1/ν)*((∫ u in Iic X, horizonDensity V ν u)-
      exp (-ν*X)*(∫ u in Iic X, exp (ν*u)*horizonDensity V ν u)) := by
  rw [horizon_envelope_equation_Iic hν hV hpos hsmall X]
  congr 2
  have he : (fun u => (1-exp (-ν*(X-u)))*V u*horizonEnvelope V ν u) =
      (fun u => horizonDensity V ν u-exp (-ν*X)*(exp (ν*u)*horizonDensity V ν u)) := by
    funext u
    have hh : exp (-ν*(X-u)) = exp (-ν*X)*exp (ν*u) := by rw [←exp_add]; congr 1; ring
    rw [hh]
    unfold horizonDensity
    ring
  rw [he,MeasureTheory.integral_sub (horizon_density_integrable hν hV hpos hsmall).integrableOn
    ((horizon_weighted_density_integrable hν hV hpos hsmall X).const_mul _),MeasureTheory.integral_const_mul]
theorem horizon_density_continuous {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) : Continuous (horizonDensity V ν) :=
  hVc.mul (horizon_envelope_control hν hV hpos hsmall).1

/-- Derivative of the actual exponentially weighted half-line flux. -/
theorem horizon_flux_derivative {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (horizonFlux V ν)
      (horizonDensity V ν X-ν*horizonFlux V ν X) X := by
  have hq := horizon_density_continuous hν hV hpos hsmall hVc
  have hL := iic_primitive_derivative (g := fun u => exp (ν*u)*horizonDensity V ν u)
    (by fun_prop) (horizon_weighted_density_integrable hν hV hpos hsmall) X
  have hE := (hasDerivAt_exp (-ν*X)).comp X ((hasDerivAt_id X).const_mul (-ν))
  have hd := hE.mul hL
  have hcancel : exp (-ν*X)*exp (ν*X) = 1 := by rw [←exp_add]; simp
  convert hd using 1
  dsimp [horizonFlux]
  calc
    _ = exp (-ν*X)*(-ν)*(∫ u in Iic X, exp (ν*u)*horizonDensity V ν u)+
      (exp (-ν*X)*exp (ν*X))*horizonDensity V ν X := by rw [hcancel]; ring
    _ = _ := by ring

/-- First derivative of the actual horizon envelope, derived from its integral
construction and FTC. No differentiability of an O term is postulated. -/
theorem horizon_envelope_derivative {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (horizonEnvelope V ν) (horizonFlux V ν X) X := by
  have hq := horizon_density_continuous hν hV hpos hsmall hVc
  have hJ := iic_primitive_derivative hq (fun Y => (horizon_density_integrable hν hV hpos hsmall).integrableOn) X
  have hL := iic_primitive_derivative (g := fun u => exp (ν*u)*horizonDensity V ν u)
    (by fun_prop) (horizon_weighted_density_integrable hν hV hpos hsmall) X
  have hE := (hasDerivAt_exp (-ν*X)).comp X ((hasDerivAt_id X).const_mul (-ν))
  have hd := ((hJ.sub (hE.mul hL)).const_mul (1/ν)).const_add 1
  have hrep : horizonEnvelope V ν = (fun Y => 1+(1/ν)*((∫ u in Iic Y, horizonDensity V ν u)-
      exp (-ν*Y)*(∫ u in Iic Y, exp (ν*u)*horizonDensity V ν u))) := by
    funext Y
    exact horizon_envelope_split hν hV hpos hsmall Y
  have hcancel : exp (-ν*X)*exp (ν*X) = 1 := by rw [←exp_add]; simp
  have ha : horizonDensity V ν X-
      (exp (-ν*X)*(-ν)*(∫ u in Iic X, exp (ν*u)*horizonDensity V ν u)+
       exp (-ν*X)*(exp (ν*X)*horizonDensity V ν X)) = ν*horizonFlux V ν X := by
    unfold horizonFlux
    calc
      _ = horizonDensity V ν X-(-ν*(exp (-ν*X)*(∫ u in Iic X, exp (ν*u)*horizonDensity V ν u))+
        (exp (-ν*X)*exp (ν*X))*horizonDensity V ν X) := by ring
      _ = _ := by rw [hcancel]; ring
  rw [hrep]
  convert hd using 1
  dsimp
  simp only [mul_one]
  rw [ha]
  field_simp

/-- Classical reduced horizon ODE, F''+nu F'=V F, for the constructed envelope. -/
theorem horizon_envelope_second_derivative {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (deriv (horizonEnvelope V ν))
      (V X*horizonEnvelope V ν X-ν*deriv (horizonEnvelope V ν) X) X := by
  have he : deriv (horizonEnvelope V ν) = horizonFlux V ν := by
    funext Y
    exact (horizon_envelope_derivative hν hV hpos hsmall hVc Y).deriv
  rw [he]
  exact horizon_flux_derivative hν hV hpos hsmall hVc X
end RWZ
