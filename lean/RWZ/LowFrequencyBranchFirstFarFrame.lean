import RWZ.LowFrequencyBranchFirstLinearForcing
import RWZ.SphericalVolterraPrimitive

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter ExteriorJost
open scoped Topology

/-- Exact factorization on the ACTUAL exterior radial Log lift.
No equality of lifts is inferred merely from equal exponentials. The
free mode is the frozen spherical function, not a second Schwarz mode. -/
theorem actual_reference_free_factor (ell : ℕ) {s Z : ℂ} (hs : s ≠ 0)
    (hZ : Z ∈ exteriorAnalyticDomain) :
    lowFrequencyAmplitudeSheetReference ell s Z = s^ell*
      Complex.exp (-s*Complex.log (exteriorAnalyticRho Z-1))*
        SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho Z) := by
  let r := exteriorAnalyticRho Z
  have hi := (exterior_analytic_inverse Z hZ).2
  have hr : r ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  have he : -s*Z = -s*r + -s*Complex.log (r-1) := by
    change r+Complex.log (r-1)=Z at hi
    rw [←hi]
    ring
  dsimp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope,
    SphericalVolterraPrimitive.freeMode,SphericalVolterraPrimitive.m,SphericalVolterraPrimitive.P]
  change Complex.exp (-s*Z)*((lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r)/r^ell)=
    s^ell*Complex.exp (-s*Complex.log (r-1))*
      (Complex.exp (-(s*r))*(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r)/(s*r)^ell)
  rw [he,Complex.exp_add,mul_pow]
  field_simp [hs,hr]
  ring

theorem actual_scaled_ray_derivative {s : ℂ} {A σ : ℝ} (hA : 0 < A) (u : ℝ) :
    HasDerivAt (fun a : ℝ => s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))
      (s*speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))) u := by
  have hd := (low_frequency_amplitude_vertical_comp_derivative A σ u
    (low_frequency_amplitude_sheet_rho_derivative _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ u).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA)))).const_mul s
  convert hd using 1
  ring

/-- Exact true-residual/Jacobian dictionary for the FREE comparison
term. This does not assert that the true kernel equals its free term.
In particular no desired far-zone error bound occurs as a premise. -/
theorem actual_free_forcing_dictionary (ell : ℕ) {s Z : ℂ} (hs : s ≠ 0)
    (hZ : Z ∈ exteriorAnalyticDomain)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    (SphericalVolterraPrimitive.kernel ell (s*exteriorAnalyticRho Z)/s)*
      lowFrequencyAmplitudeSheetPerturbation ell s Z/(s*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)) =
        s*SphericalVolterraPrimitive.forcing ell (s*exteriorAnalyticRho Z) := by
  let r := exteriorAnalyticRho Z
  have hi := (exterior_analytic_inverse Z hZ).1
  have hr : r ≠ 0 := exterior_slit_rho_ne_zero hi
  have hr1 : r-1 ≠ 0 := Complex.slitPlane_ne_zero hi
  have hF : lowFrequencyAmplitudeF r ≠ 0 := by
    have he : lowFrequencyAmplitudeF r=(r-1)/r := by dsimp [lowFrequencyAmplitudeF];field_simp
    rw [he]
    exact div_ne_zero hr1 hr
  rw [SphericalVolterraPrimitive.forcing_eq_unit ell (mul_ne_zero hs hr) hp,
    SphericalVolterraPrimitive.kernel_factor]
  dsimp only [SphericalVolterraPrimitive.forcingUnit,lowFrequencyAmplitudeSheetPerturbation]
  change ((s*r*SphericalVolterraPrimitive.kernelUnit ell (s*r))/s)*
      (lowFrequencyAmplitudeF r/r^3*lowFrequencyAmplitudeResidualRatio ell (s*r))/(s*lowFrequencyAmplitudeF r)=
    s*(SphericalVolterraPrimitive.kernelUnit ell (s*r)*lowFrequencyAmplitudeResidualRatio ell (s*r)/(s*r)^2)
  field_simp [hs,hr,hF]
  ring

/-- Actual both-bank NIA wrapper. Its polynomial nonzero guard is
DISCHARGED from the frozen actual inverse-sheet root separation. The
free term remains a comparison term, not a physical matching theorem. -/
theorem actual_nia_free_forcing_dictionary (ell : ℕ) (_hell : 2 ≤ ell) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ u : ℝ,
      (SphericalVolterraPrimitive.kernel ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/(-(ν:ℂ)))*
        lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ u)/
          ((-(ν:ℂ))*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))) =
        (-(ν:ℂ))*SphericalVolterraPrimitive.forcing ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)) := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A] with ν hν hroot
  intro σ _hσ u
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  apply actual_free_forcing_dictionary ell (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν))) hZ
  exact hroot _ hZ (by simp [exterior_ray_re])

end RWZ.LowFrequencyBranchFirst.Far
