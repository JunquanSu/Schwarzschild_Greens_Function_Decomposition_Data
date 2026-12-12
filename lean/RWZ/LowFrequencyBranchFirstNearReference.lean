import RWZ.LowFrequencyBranchFirstNearGeometry

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_reference_ratio (ell : ℕ) (s : ℂ) {Y Z : ℂ}
    (hY : Y ∈ exteriorAnalyticDomain) (hZ : Z ∈ exteriorAnalyticDomain)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    lowFrequencyAmplitudeSheetReference ell s Y/lowFrequencyAmplitudeSheetReference ell s Z =
      Complex.exp (-s*(Y-Z))*
        ((lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Y)/
          (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z))*
        (exteriorAnalyticRho Z/exteriorAnalyticRho Y)^ell := by
  have hρY := exterior_slit_rho_ne_zero (exterior_analytic_inverse Y hY).1
  have hρZ := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  have he : Complex.exp (-s*(Y-Z))=Complex.exp (-s*Y)/Complex.exp (-s*Z) := by
    rw [←Complex.exp_sub]
    congr 1
    ring
  rw [he]
  unfold lowFrequencyAmplitudeSheetReference lowFrequencyAmplitudeEnvelope
  field_simp [hρY,hρZ,hp,Complex.exp_ne_zero]
  left
  ring

theorem actual_ray_difference_norm {A σ u a : ℝ} (hσ : σ=1 ∨ σ= -1) (hau : a ≤ u) :
    ‖exteriorRayPoint A 0 σ u-exteriorRayPoint A 0 σ a‖=u-a := by
  have hh : exteriorRayPoint A 0 σ u-exteriorRayPoint A 0 σ a=
      ((σ*(u-a):ℝ):ℂ)*Complex.I := by
    unfold exteriorRayPoint
    push_cast
    ring
  rw [hh,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hau)]
  rcases hσ with rfl|rfl <;> norm_num

/-- Uniform TRUE reference-ratio bound on its derived complex near disk.
It holds for every spatial pair 0<=a<=u and both physical rays. -/
theorem actual_near_reference_bound (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ u : ℝ, 0 ≤ u → ∀ s : ℂ, ‖s‖ ≤ r/(1+u) → ∀ a ∈ Icc (0:ℝ) u,
        lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a) ≠ 0 ∧
        ‖lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a)‖ ≤ B := by
  obtain ⟨r,c,C,m,M,hr,hr1,hc,hC,hm,hM,hdata⟩ := actual_near_disk_data ell hA
  refine ⟨r,Real.exp 1*(M/m)*(C/c)^ell,hr,by positivity,?_⟩
  intro σ hσ u hu s hs a ha
  have hZ (b : ℝ) : exteriorRayPoint A 0 σ b ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ b).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hga := hdata σ hσ u hu s hs a ha
  have hgu := hdata σ hσ u hu s hs u ⟨hu,le_rfl⟩
  have hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)) ≠ 0 := norm_pos_iff.mp (hm.trans_le hga.2.2.1)
  refine ⟨low_frequency_amplitude_sheet_reference_ne_zero ell s _ (hZ a) hp,?_⟩
  rw [actual_reference_ratio ell s (hZ u) (hZ a) hp,norm_mul,norm_mul,norm_div,norm_pow,norm_div]
  have he : ‖Complex.exp (-s*(exteriorRayPoint A 0 σ u-exteriorRayPoint A 0 σ a))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ‖-s*(exteriorRayPoint A 0 σ u-exteriorRayPoint A 0 σ a)‖ := Complex.re_le_norm _
      _ = ‖s‖*(u-a) := by rw [norm_mul,norm_neg,actual_ray_difference_norm hσ ha.2]
      _ ≤ (r/(1+u))*(u-a) := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ha.2)
      _ ≤ (r/(1+u))*(1+u) := mul_le_mul_of_nonneg_left (by linarith [ha.1]) (by positivity)
      _ = r := div_mul_cancel₀ _ (by linarith : 1+u ≠ 0)
      _ ≤ 1 := hr1
  have hρ : ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ a)‖/
      ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ u)‖ ≤ C/c := by
    have hden : 0 < ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ u)‖ :=
      (by positivity : 0 < c*(1+u)).trans_le hgu.1
    apply (div_le_div_iff₀ hden hc).mpr
    have hh := mul_le_mul_of_nonneg_left (hga.2.1.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left ha.2 1) hC.le)) hc.le
    nlinarith [mul_le_mul_of_nonneg_left hgu.1 hC.le]
  exact mul_le_mul (mul_le_mul he (div_le_div₀ hM.le hgu.2.2.2.1 hm hga.2.2.1)
    (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hρ ell) (by positivity) (by positivity)

end RWZ.LowFrequencyBranchFirst.Near
