import RWZ.HorizonODE

namespace RWZ
open Real MeasureTheory Filter
open scoped Topology

/-- Positive-imaginary-frequency horizon-IN candidate from the actual integral
construction: k=i nu/2. Its ODE and unit boundary are proved below. -/
noncomputable def horizonIN (V : ℝ → ℝ) (ν X : ℝ) : ℝ := exp (ν*X/2)*horizonEnvelope V ν X
noncomputable def horizonINprime (V : ℝ → ℝ) (ν X : ℝ) : ℝ :=
  exp (ν*X/2)*((ν/2)*horizonEnvelope V ν X+horizonFlux V ν X)

theorem horizon_in_derivative {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (horizonIN V ν) (horizonINprime V ν X) X := by
  have hE := (hasDerivAt_exp (ν*X/2)).comp X (((hasDerivAt_id X).const_mul ν).div_const 2)
  have hF := horizon_envelope_derivative hν hV hpos hsmall hVc X
  convert hE.mul hF using 1
  unfold horizonINprime
  dsimp
  ring

/-- Actual classical radial equation H''=(nu^2/4+V)H. -/
theorem horizon_in_second_derivative {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hVc : Continuous V) (X : ℝ) :
    HasDerivAt (deriv (horizonIN V ν)) ((ν^2/4+V X)*horizonIN V ν X) X := by
  have hE := (hasDerivAt_exp (ν*X/2)).comp X (((hasDerivAt_id X).const_mul ν).div_const 2)
  have hF := horizon_envelope_derivative hν hV hpos hsmall hVc X
  have hG := horizon_flux_derivative hν hV hpos hsmall hVc X
  have hd := hE.mul ((hF.const_mul (ν/2)).add hG)
  have he : deriv (horizonIN V ν) = horizonINprime V ν := by
    funext Y
    exact (horizon_in_derivative hν hV hpos hsmall hVc Y).deriv
  rw [he]
  convert hd using 1
  dsimp [horizonIN,horizonINprime,horizonDensity]
  ring

theorem horizon_in_unit_boundary {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) :
    Tendsto (fun X => horizonIN V ν X/exp (ν*X/2)) atBot (𝓝 1) := by
  have he : (fun X => horizonIN V ν X/exp (ν*X/2)) = horizonEnvelope V ν := by
    funext X
    unfold horizonIN
    field_simp
  rw [he]
  exact horizon_envelope_atBot hν hV hpos hsmall

/-- Relative 1+O(1/nu) radial bound, now on the constructed ODE solution. -/
theorem horizon_in_relative_error {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hlarge : 2*potentialMass V ≤ ν) (X : ℝ) :
    |horizonIN V ν X/exp (ν*X/2)-1| ≤ 2*potentialMass V/ν := by
  have he : horizonIN V ν X/exp (ν*X/2) = horizonEnvelope V ν X := by
    unfold horizonIN
    field_simp
  rw [he]
  exact horizon_envelope_error hν hV hpos hlarge X
end RWZ
