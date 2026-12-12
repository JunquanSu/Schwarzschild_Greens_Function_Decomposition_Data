import RWZ.LowFrequencyAmplitudeBankOrdered
import RWZ.LowFrequencyAmplitudeAngularState

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual selected Jost system on the physical half-ray for ALL small
angular directions of the compatible bank. Both ordinary spatial rows and
both tangent factors are retained. No matching or reference premise. -/
theorem low_frequency_amplitude_bank_actual_system (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeAngularM ell s A σ t ≠ 0 ∧
        HasDerivAt (lowFrequencyAmplitudeAngularE ell s A σ)
          (lowFrequencyAmplitudeAngularG ell s A σ t/(lowFrequencyAmplitudeAngularM ell s A σ t)^2) t ∧
        HasDerivAt (lowFrequencyAmplitudeAngularG ell s A σ)
          (-lowFrequencyAmplitudeAngularR ell s A σ t*(lowFrequencyAmplitudeAngularM ell s A σ t)^2*
            lowFrequencyAmplitudeAngularE ell s A σ t) t) := by
  obtain ⟨c,hc,he⟩ := low_frequency_amplitude_bank_actual_polynomial_lower ell A hA
  filter_upwards [he,self_mem_nhdsWithin] with ν hν hν0 s hsn σ hσ hd t ht
  change 0<ν at hν0
  have hs0 : s ≠ 0 := by intro hz; simp only [hz,norm_zero] at hsn; linarith
  have hZ : 0<(exteriorRayPoint A 0 σ t).re := by simpa [exterior_ray_re] using hA
  have hP : (lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) ≠ 0 := norm_pos_iff.mp
    ((mul_pos hc (pow_pos (by positivity) ell)).trans_le (hν s hsn σ hσ hd t ht))
  refine ⟨low_frequency_amplitude_sheet_reference_ne_zero ell s _ (Or.inl hZ) hP,?_,?_⟩
  · have h := low_frequency_amplitude_vertical_comp_derivative A σ t
      (low_frequency_amplitude_sheet_actual_ratio_derivative ell hell hσ hZ hs0 hd hP)
    convert h using 1
    dsimp [lowFrequencyAmplitudeAngularE,lowFrequencyAmplitudeAngularG,lowFrequencyAmplitudeAngularM]
    ring
  · have h := (low_frequency_amplitude_vertical_comp_derivative A σ t
      (low_frequency_amplitude_sheet_actual_flux_derivative ell hell hσ hZ hs0 hd hP)).const_mul (speed σ)
    convert h using 1
    dsimp [lowFrequencyAmplitudeAngularR,lowFrequencyAmplitudeAngularM,lowFrequencyAmplitudeAngularE,
      lowFrequencyAmplitudeAngularG]
    ring

theorem low_frequency_amplitude_bank_actual_state_regular (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      Continuous (fun t : ℝ => lowFrequencyAmplitudeAngularE ell s A σ (max t 0)) ∧
      Continuous (fun t : ℝ => lowFrequencyAmplitudeAngularG ell s A σ (max t 0)) ∧
      Continuous (fun t : ℝ => lowFrequencyAmplitudeAngularR ell s A σ (max t 0))) := by
  apply (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_system ell hell A hA)
    (low_frequency_amplitude_bank_actual_regular ell A hA)).mono
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  have hsys := hp.1 σ hσ hd
  have hreg := hp.2 σ hσ hd
  have hE : ContinuousOn (lowFrequencyAmplitudeAngularE ell s A σ) (Ici 0) :=
    fun t ht => (hsys t ht).2.1.continuousAt.continuousWithinAt
  have hG : ContinuousOn (lowFrequencyAmplitudeAngularG ell s A σ) (Ici 0) :=
    fun t ht => (hsys t ht).2.2.continuousAt.continuousWithinAt
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  exact ⟨hE.comp_continuous hmax (fun t => by simpa only [mem_Ici] using (le_max_right t (0:ℝ))),
    hG.comp_continuous hmax (fun t => by simpa only [mem_Ici] using (le_max_right t (0:ℝ))),continuous_const.mul hreg.2.2.1⟩

theorem low_frequency_amplitude_bank_actual_fixed_bounds (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∃ CE CM : ℝ, 0<CE ∧ 0<CM ∧
        (∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeAngularE ell s A σ t‖ ≤ CE) ∧
        (∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeAngularM ell s A σ t‖ ≤ CM)) := by
  filter_upwards [low_frequency_amplitude_bank_actual_state_regular ell hell A hA,self_mem_nhdsWithin]
    with ν hreg hν s hsn σ hσ hd
  change 0<ν at hν
  have hs0 : s ≠ 0 := by intro hz; simp only [hz,norm_zero] at hsn; linarith
  have hunit := low_frequency_amplitude_angular_actual_E_unit ell hell hA hσ hs0 hd
  have hext : Tendsto (fun t : ℝ => lowFrequencyAmplitudeAngularE ell s A σ (max t 0)) atTop (𝓝 1) := by
    apply hunit.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [max_eq_left ht]
  obtain ⟨CE,hCE,hEb⟩ := low_frequency_amplitude_continuous_right_bound (hreg s hsn σ hσ hd).1
    (by simpa only [norm_one] using hext.norm)
  let e := fun t : ℝ => Complex.exp (-s*exteriorRayPoint A 0 σ t)
  have hM : Continuous (lowFrequencyAmplitudeAngularM ell s A σ) :=
    low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA
  have hec : Continuous e := by dsimp [e]; unfold exteriorRayPoint; fun_prop
  have hQ := hM.div hec (fun t => Complex.exp_ne_zero _)
  obtain ⟨CQ,hCQ,hQb⟩ := low_frequency_amplitude_continuous_right_bound hQ
    (low_frequency_amplitude_vertical_reference_unit_rows ell s hA hσ).1.norm
  refine ⟨CE,CQ*Real.exp (-s.re*A),hCE,mul_pos hCQ (Real.exp_pos _),?_,?_⟩
  · intro t ht
    simpa only [max_eq_left ht] using hEb t ht
  · intro t ht
    calc
      _ = ‖lowFrequencyAmplitudeAngularM ell s A σ t/e t‖*‖e t‖ := by
        rw [norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]
      _ ≤ _ := mul_le_mul (hQb t ht) (low_frequency_amplitude_angular_exponential_bound s A σ t hd ht)
        (norm_nonneg _) hCQ.le

end RWZ
