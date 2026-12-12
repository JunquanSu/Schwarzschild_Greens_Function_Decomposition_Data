import RWZ.LowFrequencyAmplitudeBankPolynomial
import RWZ.LowFrequencyAmplitudeAngularResidual

namespace RWZ
open Set Filter Complex Polynomial Finset ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_bank_actual_residual_quotient (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, ‖s‖=ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeResidualRatio ell
          (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t))‖ ≤ B := by
  classical
  let Q := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  let S : ℝ := ∑ j ∈ range (ell+1),‖Q.coeff j‖
  have hS : 0≤S := Finset.sum_nonneg (fun j hj => norm_nonneg _)
  have hdeg : Q.natDegree ≤ ell := by simpa [Q] using low_frequency_amplitude_residual_degree ell
  obtain ⟨c,hc,he⟩ := low_frequency_amplitude_bank_actual_polynomial_lower ell A hA
  refine ⟨(S+1)/c,div_pos (by linarith) hc,he.mono ?_⟩
  intro ν hν s hsn σ hσ hd t ht
  let z := s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let W := (1+‖z‖)^ell
  have hW : 0<W := pow_pos (by positivity) _
  have hl : c*W ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ := hν s hsn σ hσ hd t ht
  have hn : 0<‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ := (mul_pos hc hW).trans_le hl
  have hu : ‖Q.eval z‖ ≤ S*W := spherical_sheet_polynomial_upper Q ell hdeg z
  have hv : W ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖/c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hl
  change ‖Q.eval z/(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ ≤ _
  rw [norm_div]
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ S*W := hu
    _ ≤ (S+1)*W := by nlinarith [hW.le]
    _ ≤ (S+1)*(‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖/c) :=
      mul_le_mul_of_nonneg_left hv (by linarith)
    _ = _ := by ring

/-- Actual inverse-cube residual bound UNIFORM over every angular direction
of each compatible bank and the complete physical vertical half-ray. -/
theorem low_frequency_amplitude_bank_actual_residual_majorant (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, ‖s‖=ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ t)‖ ≤
          K/(1+t)^3 := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨B,hB,he⟩ := low_frequency_amplitude_bank_actual_residual_quotient ell A hA
  have hn : 0<1+1/c := by positivity
  refine ⟨((1+1/c)*B)/c^3,div_pos (mul_pos hn hB) (pow_pos hc _),he.mono ?_⟩
  intro ν hν s hsn σ hσ hd t ht
  let Z := exteriorRayPoint A 0 σ t
  let r := exteriorAnalyticRho Z
  have hZA : Z.re=A := by simp [Z,exterior_ray_re]
  have him : |Z.im|=t := by rcases hσ with rfl|rfl <;> simp [Z,exteriorRayPoint,abs_of_nonneg ht]
  have hl : c*(1+t) ≤ ‖r‖ := by simpa only [him] using (hgeom Z hZA).1
  have hcn : c≤‖r‖ := by nlinarith
  have hr : 0<‖r‖ := hc.trans_le hcn
  have hF : ‖lowFrequencyAmplitudeF r‖ ≤ 1+1/c := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖1/r‖ := norm_sub_le _ _
      _ = 1+1/‖r‖ := by simp [norm_div]
      _ ≤ _ := add_le_add_left (one_div_le_one_div_of_le hc hcn) _
  have hq := hν s hsn σ hσ hd t ht
  have hp : (c*(1+t))^3 ≤ ‖r‖^3 := pow_le_pow_left₀ (by positivity) hl _
  change ‖lowFrequencyAmplitudeF r/r^3*lowFrequencyAmplitudeResidualRatio ell (s*r)‖ ≤ _
  rw [norm_mul,norm_div,norm_pow]
  calc
    _ ≤ ((1+1/c)/‖r‖^3)*B :=
      mul_le_mul (div_le_div_of_nonneg_right hF (pow_pos hr _).le) hq (norm_nonneg _) (by positivity)
    _ ≤ ((1+1/c)/(c*(1+t))^3)*B :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn.le (by positivity) hp) hB.le
    _ = _ := by rw [mul_pow]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem low_frequency_amplitude_bank_actual_reference_nonzero (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, ‖s‖=ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := low_frequency_amplitude_bank_actual_polynomial_lower ell A hA
  apply he.mono
  intro ν hν s hsn σ hσ hd t ht
  have hZ : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain :=
    Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
  apply low_frequency_amplitude_sheet_reference_ne_zero ell s _ hZ
  exact norm_pos_iff.mp ((mul_pos hc (pow_pos (by positivity) ell)).trans_le (hν s hsn σ hσ hd t ht))

end RWZ
