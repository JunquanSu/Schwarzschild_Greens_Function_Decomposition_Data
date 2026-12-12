import RWZ.LowFrequencyBranchFirstNearIntegral

namespace RWZ.LowFrequencyBranchFirst.ZeroTail
open Set Filter MeasureTheory intervalIntegral ExteriorJost Polynomial
open scoped Topology

noncomputable def poleCoefficient (ell : ℕ) : ℂ :=
  (3-(ell:ℂ)*((ell:ℂ)+2))/(2*(ell:ℂ)+1)

theorem actual_free_double_pole_dictionary (ell : ℕ) (hell : 1 ≤ ell) :
    SphericalVolterraPrimitive.HasLaurentPrincipalPart (SphericalVolterraPrimitive.forcing ell)
      (poleCoefficient ell) 1 := by
  simpa only [poleCoefficient,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    SphericalVolterraPrimitive.forcing_residue ell hell

theorem actual_zero_residual_dictionary (ell : ℕ) (A σ u : ℝ) :
    lowFrequencyAmplitudeVerticalR ell 0 A σ u=
      (speed σ)^2*(lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^3*
          (3-(ell:ℂ)*((ell:ℂ)+2))) := by
  simp only [lowFrequencyAmplitudeVerticalR,lowFrequencyAmplitudeSheetPerturbation,
    Complex.ofReal_zero,neg_zero,zero_mul,SphericalVolterraPrimitive.residual_ratio_zero]

noncomputable def remainder (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-
      poleCoefficient ell*(speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^2)

/-- Exact actual zero-tail subtraction, with the SAME E0. The double
pole coefficient agrees with the closed free forcing. This controls
the actual A0 outer tail rather than assuming it cancels the model. -/
theorem actual_zero_density_decomposition (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    remainder ell A σ t u=poleCoefficient ell*
      ((actualRemainderDensity ell A σ t u/exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u+
      (speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^2)*
          (lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1)) := by
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr : r≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ hZ).1
  have hn : 2*(ell:ℂ)+1≠0 := by exact_mod_cast (by omega : 2*ell+1≠0)
  have hfirst := actual_zero_kernel_first_density ell hA hσ t u htu
  change lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*(speed σ)^2*
    ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF r/r^2)=
      speed σ*lowFrequencyAmplitudeF r*(1/r+radialRemainder (2*ell)
        (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) r) at hfirst
  have hid : lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u=
      poleCoefficient ell*(speed σ*lowFrequencyAmplitudeF r/r^2+actualRemainderDensity ell A σ t u/r) := by
    calc
      _ = (poleCoefficient ell/r)*(lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*(speed σ)^2*
          ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF r/r^2)) := by
        rw [actual_zero_residual_dictionary]
        unfold poleCoefficient
        change lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*((speed σ)^2*
          (lowFrequencyAmplitudeF r/r^3*(3-(ell:ℂ)*((ell:ℂ)+2))))=
          (((3-(ell:ℂ)*((ell:ℂ)+2))/(2*(ell:ℂ)+1))/r)*
            (lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*(speed σ)^2*
              ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF r/r^2))
        field_simp [hr,hn]
        ring
      _ = _ := by
        rw [hfirst]
        unfold actualRemainderDensity
        change _=poleCoefficient ell*(speed σ*lowFrequencyAmplitudeF r/r^2+
          speed σ*lowFrequencyAmplitudeF r*radialRemainder (2*ell)
            (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) r/r)
        field_simp [hr]
        ring
  unfold remainder
  rw [hid]
  change (poleCoefficient ell*(speed σ*lowFrequencyAmplitudeF r/r^2+actualRemainderDensity ell A σ t u/r))*_
    -poleCoefficient ell*(speed σ*lowFrequencyAmplitudeF r/r^2)=_
  ring

end RWZ.LowFrequencyBranchFirst.ZeroTail
