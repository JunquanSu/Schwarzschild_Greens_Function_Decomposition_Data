import RWZ.LowFrequencyBranchFirstFarKernel

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

noncomputable def differenceDensity (ell : ℕ) (ν A σ u a : ℝ) : ℂ :=
  (lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ a)^2*
    (1-lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))*
      Complex.exp ((-2*(ν:ℂ))*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1))))

/-- Identification with the literal TRUE-minus-free-path kernel
integrand, on both actual NIA rays. No desired error/family premise. -/
theorem actual_difference_density_dictionary (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ u a : ℝ,
      (lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ a)^2-
        (SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)))^2*
            lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)) =
              differenceDensity ell ν A σ u a := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A] with ν hν hroot
  intro σ _hσ u a
  have hZ (b : ℝ) : exteriorRayPoint A 0 σ b ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ b).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have he := actual_free_kernel_integrand_difference ell
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν)))
    (hZ u) (hZ a) (hroot _ (hZ a) (by simp [exterior_ray_re]))
  simpa only [lowFrequencyAmplitudeVerticalM,differenceDensity,mul_neg,neg_mul] using he

/-- A derived uniform NONZERO-frequency true-kernel error density.
The long-ray phase uses a real-part exponential bound, and the same
actual reference ratio bound as the genuine Jost Volterra equation. -/
theorem actual_difference_density_bound (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C0 C1 L : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ a u : ℝ, 0 ≤ a → a ≤ u →
        ‖differenceDensity ell ν A σ u a‖ ≤ C0/(1+a)+C1*ν*(L+Real.log (1+u)) := by
  obtain ⟨B,hB,hratio⟩ := low_frequency_amplitude_actual_vertical_reference_ratio ell A hA
  obtain ⟨c,C,hc,_hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨L,D,hL,hD,hphase⟩ := actual_relative_phase_difference_bound A hA
  let F0 := 1+1/c
  have hF0 : 0 < F0 := by dsimp [F0];positivity
  refine ⟨B^2/c,B^2*F0*D,L,by positivity,by positivity,hL,?_⟩
  have hν1 : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hratio,hν1] with ν hν hrat hνle
  intro σ hσ a u ha hau
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  let z := (-2*(ν:ℂ))*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-Complex.log (r-1))
  have him : |(exteriorRayPoint A 0 σ a).im|=a := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg ha]
  have hl : c*(1+a) ≤ ‖r‖ := by
    simpa only [him] using (hgeom (exteriorRayPoint A 0 σ a) (by simp [exterior_ray_re])).1
  have hcn : c ≤ ‖r‖ := by nlinarith
  have hr : 0 < ‖r‖ := hc.trans_le hcn
  have hFinv : ‖1-lowFrequencyAmplitudeF r‖ ≤ (1/c)/(1+a) := by
    have he : 1-lowFrequencyAmplitudeF r=1/r := by unfold lowFrequencyAmplitudeF;ring
    rw [he,norm_div,norm_one]
    calc
      _ ≤ 1/(c*(1+a)) := one_div_le_one_div_of_le (by positivity) hl
      _ = _ := by rw [div_div]
  have hF : ‖lowFrequencyAmplitudeF r‖ ≤ F0 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖1/r‖ := norm_sub_le _ _
      _ = 1+1/‖r‖ := by simp [norm_div]
      _ ≤ _ := add_le_add_left (one_div_le_one_div_of_le hc hcn) _
  have hz : ‖Complex.exp z-1‖ ≤ D*ν*(L+Real.log (1+u)) :=
    hphase σ hσ ν a u (show 0≤ν from le_of_lt hν) hνle ha hau
  have heta : ‖1-lowFrequencyAmplitudeF r*Complex.exp z‖ ≤
      (1/c)/(1+a)+F0*(D*ν*(L+Real.log (1+u))) := by
    have he : 1-lowFrequencyAmplitudeF r*Complex.exp z =
        (1-lowFrequencyAmplitudeF r)+lowFrequencyAmplitudeF r*(1-Complex.exp z) := by ring
    rw [he]
    have hsign : ‖1-Complex.exp z‖=‖Complex.exp z-1‖ := norm_sub_rev _ _
    exact (norm_add_le _ _).trans (by
      rw [norm_mul,hsign]
      exact add_le_add hFinv (mul_le_mul hF hz (norm_nonneg _) hF0.le))
  unfold differenceDensity
  change ‖(lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ a)^2*
    (1-lowFrequencyAmplitudeF r*Complex.exp z)‖ ≤ _
  rw [norm_mul,norm_pow]
  calc
    _ ≤ B^2*((1/c)/(1+a)+F0*(D*ν*(L+Real.log (1+u)))) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hrat σ hσ a u ha hau) 2) heta
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RWZ.LowFrequencyBranchFirst.Far
