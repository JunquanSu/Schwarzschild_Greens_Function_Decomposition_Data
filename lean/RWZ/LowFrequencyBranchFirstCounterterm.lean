import RWZ.LowFrequencyBranchFirstKernel

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- What remains after subtracting dr/r. Every coefficient and finite
index is explicit. This is not an assigned physical frequency jet. -/
noncomputable def radialRemainder (n : ℕ) (a r : ℂ) : ℂ :=
  ((n+1:ℕ):ℂ)*((∑ j ∈ Finset.range n, r^(j+1)/((j+1:ℕ):ℂ))+
    Complex.log (r-1)-radialPrimitive n a)/r^(n+2)

theorem exact_radial_subtraction (n : ℕ) (a : ℂ) {r : ℂ} (hr : r ≠ 0) :
    ((n+1:ℕ):ℂ)*(radialPrimitive n r-radialPrimitive n a)/r^(n+2) =
      1/r+radialRemainder n a r := by
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  unfold radialRemainder radialPrimitive
  rw [Finset.sum_range_succ]
  rw [show n+2=(n+1)+1 by omega,pow_succ]
  push_cast at hn ⊢
  field_simp [hr,hn]
  ring

/-- Concrete consumption by the actual frozen kernel and the explicit
actual residual first-jet coefficient. TWO residual tangent factors and
ONE inverse kernel tangent leave exactly speed sigma, as for d rho. -/
theorem actual_zero_kernel_first_density (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*(speed σ)^2*
      ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
        (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^2) =
      speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*
        (1/exteriorAnalyticRho (exteriorRayPoint A 0 σ u)+
          radialRemainder (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
            (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))) := by
  let a := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hr : r ≠ 0 := exterior_slit_rho_ne_zero
    (exterior_analytic_inverse _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ u).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  rw [actual_zero_kernel ell hA hσ t u htu]
  change (radialPrimitive (2*ell) r-radialPrimitive (2*ell) a)/(speed σ*r^(2*ell))*
    (speed σ)^2*((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF r/r^2)=
      speed σ*lowFrequencyAmplitudeF r*(1/r+radialRemainder (2*ell) a r)
  rw [←exact_radial_subtraction (2*ell) a hr]
  push_cast
  rw [pow_add]
  field_simp [hr,hv]
  ring

end RWZ.LowFrequencyBranchFirst
