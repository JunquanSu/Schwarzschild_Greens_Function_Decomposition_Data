import RWZ.LowFrequencyAmplitudeAngularPolynomial
import RWZ.SphericalSheetSeparationMajorant
import RWZ.LowFrequencyAmplitudeLateralFrame

namespace RWZ
open Set Filter Complex Polynomial Finset
open scoped Topology

theorem low_frequency_amplitude_angular_actual_residual_quotient (ell : ℕ) (A : ℝ) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν →
        ∀ Z : ℂ, Z ∈ exteriorAnalyticDomain → Z.re=A →
          ‖lowFrequencyAmplitudeResidualRatio ell (s*exteriorAnalyticRho Z)‖ ≤ B := by
  classical
  let Q := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  let S : ℝ := ∑ j ∈ range (ell+1), ‖Q.coeff j‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j hj => norm_nonneg _)
  have hdeg : Q.natDegree ≤ ell := by simpa [Q] using low_frequency_amplitude_residual_degree ell
  obtain ⟨κ,c,hκ,hc,he⟩ := low_frequency_amplitude_angular_actual_polynomial_lower ell A
  refine ⟨κ,(S+1)/c,hκ,div_pos (by linarith) hc,?_⟩
  filter_upwards [he] with ν hν s hs him Z hZ hZA
  let z := s*exteriorAnalyticRho Z
  let W := (1+‖z‖)^ell
  have hW : 0 < W := pow_pos (by positivity) _
  have hl : c*W ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ := hν s hs him Z hZ hZA
  have hden : 0 < ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ := (mul_pos hc hW).trans_le hl
  have hu : ‖Q.eval z‖ ≤ S*W := spherical_sheet_polynomial_upper Q ell hdeg z
  have hv : W ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖/c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hl
  change ‖Q.eval z/(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ ≤ _
  rw [norm_div]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ S*W := hu
    _ ≤ (S+1)*W := by nlinarith [hW.le]
    _ ≤ (S+1)*(‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖/c) :=
      mul_le_mul_of_nonneg_left hv (by linarith)
    _ = _ := by ring

/-- Uniform inverse-cube majorant on the actual whole vertical sheet for
a nonzero complex-frequency opening about the NIA. No L1/residual premise. -/
theorem low_frequency_amplitude_angular_actual_residual_majorant (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ Z : ℂ, Z.re=A →
        ‖lowFrequencyAmplitudeSheetPerturbation ell s Z‖ ≤ K/(1+|Z.im|)^3 := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨κ,B,hκ,hB,he⟩ := low_frequency_amplitude_angular_actual_residual_quotient ell A
  have hn : 0 < 1+1/c := by positivity
  refine ⟨κ,((1+1/c)*B)/c^3,hκ,div_pos (mul_pos hn hB) (pow_pos hc _),?_⟩
  filter_upwards [he] with ν hν s hs him Z hZA
  have hZ : 0<Z.re := hZA.symm ▸ hA
  let r := exteriorAnalyticRho Z
  let t := 1+|Z.im|
  have ht : 0<t := by dsimp [t]; positivity
  have hl : c*t ≤ ‖r‖ := (hgeom Z hZA).1
  have hcn : c ≤ ‖r‖ := by dsimp [t] at hl; nlinarith [abs_nonneg Z.im]
  have hr : 0<‖r‖ := hc.trans_le hcn
  have hF : ‖lowFrequencyAmplitudeF r‖ ≤ 1+1/c := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖1/r‖ := norm_sub_le _ _
      _ = 1+1/‖r‖ := by simp [norm_div]
      _ ≤ _ := add_le_add_left (one_div_le_one_div_of_le hc hcn) _
  have hq := hν s hs him Z (Or.inl hZ) hZA
  have hp : (c*t)^3 ≤ ‖r‖^3 := pow_le_pow_left₀ (mul_pos hc ht).le hl _
  change ‖lowFrequencyAmplitudeF r/r^3*lowFrequencyAmplitudeResidualRatio ell (s*r)‖ ≤ _
  rw [norm_mul,norm_div,norm_pow]
  calc
    _ ≤ ((1+1/c)/‖r‖^3)*B :=
      mul_le_mul (div_le_div_of_nonneg_right hF (pow_pos hr _).le) hq (norm_nonneg _) (by positivity)
    _ ≤ ((1+1/c)/(c*t)^3)*B :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn.le (pow_pos (mul_pos hc ht) _) hp) hB.le
    _ = _ := by
      change ((1+1/c)/(c*t)^3)*B = ((1+1/c)*B/c^3)/t^3
      rw [mul_pow]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

theorem low_frequency_amplitude_angular_actual_reference_nonzero (ell : ℕ) (A : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ Z : ℂ,
        Z ∈ exteriorAnalyticDomain → Z.re=A → lowFrequencyAmplitudeSheetReference ell s Z ≠ 0 := by
  obtain ⟨κ,c,hκ,hc,he⟩ := low_frequency_amplitude_angular_actual_polynomial_lower ell A
  refine ⟨κ,hκ,?_⟩
  filter_upwards [he] with ν hν s hs him Z hZ hZA
  apply low_frequency_amplitude_sheet_reference_ne_zero ell s Z hZ
  apply norm_pos_iff.mp
  exact (mul_pos hc (pow_pos (by positivity) ell)).trans_le (hν s hs him Z hZ hZA)

end RWZ
