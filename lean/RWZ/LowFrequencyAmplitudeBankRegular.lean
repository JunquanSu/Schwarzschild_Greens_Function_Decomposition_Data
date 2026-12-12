import RWZ.LowFrequencyAmplitudeBankWindow
import RWZ.LowFrequencyAmplitudeAngularRegular

namespace RWZ
open Set Filter Complex Polynomial ExteriorJost
open scoped Topology

/-- Regularity is obtained on the physical half-ray. The clamped extension
only supplies a global continuous comparison integrand; no false reference
nonvanishing on the opposite half-ray is used. -/
theorem low_frequency_amplitude_bank_actual_regular (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ (max t 0))) ∧
      Continuous (fun t : ℝ => ((lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ (max t 0)))^2)⁻¹) ∧
      Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ (max t 0))) ∧
      ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t) ≠ 0) := by
  obtain ⟨c,hc,he⟩ := low_frequency_amplitude_bank_actual_polynomial_lower ell A hA
  apply he.mono
  intro ν hν s hsn σ hσ hd
  let r := fun t : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ (max t 0))
  let M := fun t : ℝ => lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ (max t 0))
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hr : Continuous r := (low_frequency_amplitude_angular_rho_vertical_continuous A σ hA).comp hmax
  have hM : Continuous M := (low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA).comp hmax
  have hZ (t : ℝ) : exteriorRayPoint A 0 σ (max t 0) ∈ exteriorAnalyticDomain :=
    Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
  have hrn (t : ℝ) : r t ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ t)).1
  have hpn (t : ℝ) : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r t) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hc (pow_pos (by positivity) ell)).trans_le
      (hν s hsn σ hσ hd (max t 0) (le_max_right _ _)))
  have hMn (t : ℝ) : M t ≠ 0 := low_frequency_amplitude_sheet_reference_ne_zero ell s _ (hZ t) (hpn t)
  have hq : Continuous (fun t : ℝ => lowFrequencyAmplitudeResidualRatio ell (s*r t)) := by
    unfold lowFrequencyAmplitudeResidualRatio
    exact (Polynomial.continuous _ |>.comp (continuous_const.mul hr)).div
      (Polynomial.continuous _ |>.comp (continuous_const.mul hr)) hpn
  have hR : Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ (max t 0))) :=
    ((continuous_const.sub (continuous_const.div hr hrn)).div (hr.pow 3)
      (fun t => pow_ne_zero _ (hrn t))).mul hq
  refine ⟨hM,(hM.pow 2).inv₀ (fun t => pow_ne_zero _ (hMn t)),hR,?_⟩
  intro t ht
  have hP := hν s hsn σ hσ hd t ht
  apply low_frequency_amplitude_sheet_reference_ne_zero ell s _
    (Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA))
  exact norm_pos_iff.mp ((mul_pos hc (pow_pos (by positivity) ell)).trans_le hP)

end RWZ
