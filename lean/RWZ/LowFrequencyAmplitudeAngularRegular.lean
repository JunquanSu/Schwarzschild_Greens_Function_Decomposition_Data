import RWZ.LowFrequencyAmplitudeAngularKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RWZ
open Set Filter Complex ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_angular_rho_vertical_continuous (A σ : ℝ) (hA : 0<A) :
    Continuous (fun t : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hZ : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain :=
    Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
  exact (low_frequency_amplitude_sheet_rho_derivative _ hZ).continuousAt.comp
    (show ContinuousAt (fun t : ℝ => exteriorRayPoint A 0 σ t) t by unfold exteriorRayPoint; fun_prop)

theorem low_frequency_amplitude_angular_actual_regular (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ : ℝ, 0<κ ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ : ℝ,
        Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ t)) ∧
        Continuous (fun u : ℝ => ((lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u))^2)⁻¹) ∧
        (∀ t : ℝ, Continuous (lowFrequencyAmplitudeAngularKernel ell s A σ t)) ∧
        (∀ u : ℝ, Continuous (fun t => lowFrequencyAmplitudeAngularKernel ell s A σ t u)) := by
  obtain ⟨κ,c,hκ,hc,he⟩ := low_frequency_amplitude_angular_actual_polynomial_lower ell A
  refine ⟨κ,hκ,he.mono ?_⟩
  intro ν hν s hs him σ
  let r := fun t : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let M := fun t : ℝ => lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t)
  have hr : Continuous r := low_frequency_amplitude_angular_rho_vertical_continuous A σ hA
  have hM : Continuous M := low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA
  have hZ (t : ℝ) : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain :=
    Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
  have hrn (t : ℝ) : r t ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ t)).1
  have hpn (t : ℝ) : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r t) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hc (pow_pos (by positivity) ell)).trans_le
      (hν s hs him _ (hZ t) (by simp [exterior_ray_re])))
  have hMn (t : ℝ) : M t ≠ 0 := low_frequency_amplitude_sheet_reference_ne_zero ell s _ (hZ t) (hpn t)
  have hq : Continuous (fun t : ℝ => lowFrequencyAmplitudeResidualRatio ell (s*r t)) := by
    unfold lowFrequencyAmplitudeResidualRatio
    apply (Polynomial.continuous _ |>.comp (continuous_const.mul hr)).div
      (Polynomial.continuous _ |>.comp (continuous_const.mul hr)) hpn
  have hR : Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ t)) :=
    ((continuous_const.sub (continuous_const.div hr hrn)).div (hr.pow 3)
      (fun t => pow_ne_zero _ (hrn t))).mul hq
  have hI : Continuous (fun u : ℝ => (M u^2)⁻¹) := (hM.pow 2).inv₀ (fun u => pow_ne_zero _ (hMn u))
  let P := fun t : ℝ => ∫ u in (0:ℝ)..t, (M u^2)⁻¹
  have hP (t : ℝ) : HasDerivAt P ((M t^2)⁻¹) t :=
    intervalIntegral.integral_hasDerivAt_right (hI.intervalIntegrable 0 t)
      hI.aestronglyMeasurable.stronglyMeasurableAtFilter hI.continuousAt
  have hcP : Continuous P := continuous_iff_continuousAt.mpr (fun t => (hP t).continuousAt)
  have hK (t u : ℝ) : lowFrequencyAmplitudeAngularKernel ell s A σ t u=M u^2*(P (max t u)-P t) := by
    rw [low_frequency_amplitude_angular_kernel_primitive]
    change M u^2*(∫ v in t..max t u, (M v)⁻¹^2)=_
    simp only [inv_pow]
    dsimp [P]
    rw [intervalIntegral.integral_interval_sub_left (hI.intervalIntegrable 0 (max t u))
      (hI.intervalIntegrable 0 t)]
  refine ⟨hR,hI,?_,?_⟩
  · intro t
    have h : Continuous (fun u : ℝ => M u^2*(P (max t u)-P t)) :=
      (hM.pow 2).mul ((hcP.comp (continuous_const.max continuous_id)).sub continuous_const)
    exact h.congr (fun u => (hK t u).symm)
  · intro u
    have h : Continuous (fun t : ℝ => M u^2*(P (max t u)-P t)) :=
      continuous_const.mul ((hcP.comp (continuous_id.max continuous_const)).sub hcP)
    exact h.congr (fun t => (hK t u).symm)

end RWZ
