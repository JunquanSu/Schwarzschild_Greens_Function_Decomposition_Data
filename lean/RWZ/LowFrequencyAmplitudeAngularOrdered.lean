import RWZ.LowFrequencyAmplitudeAngularRegular
import RWZ.LowFrequencyAmplitudeVerticalWeight

namespace RWZ
open Set Filter Complex ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeAngularInteraction (ell : ℕ) (s : ℂ)
    (A σ X u : ℝ) : ℂ :=
  -lowFrequencyAmplitudeAngularPathKernel ell s A σ (max (-X) 0) (-u)*
    lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ (-u))

theorem low_frequency_amplitude_angular_kernel_zero (ell : ℕ) (s : ℂ) (A σ : ℝ)
    {t u : ℝ} (htu : u ≤ t) : lowFrequencyAmplitudeAngularKernel ell s A σ t u=0 := by
  simp only [lowFrequencyAmplitudeAngularKernel,max_eq_left htu,intervalIntegral.integral_same]

/-- A common TRUE ordered comparison operator on a genuine complex NIA
neighborhood. The frequency-independent Bochner L1 weight is derived from
the actual reference, residual and inverse sheet. This does not yet identify
the operator solution with actual UP as s->0 in the complex neighborhood. -/
theorem low_frequency_amplitude_angular_actual_ordered_kernel (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ C : ℝ, 0<κ ∧ 0<C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        0 ≤ (damping s σ).re → ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
          K.kernel=lowFrequencyAmplitudeAngularInteraction ell s A σ := by
  obtain ⟨κk,B,hκk,hB,hek⟩ := low_frequency_amplitude_angular_actual_kernel_bound ell A hA
  obtain ⟨κr,D,hκr,hD,her⟩ := low_frequency_amplitude_angular_actual_residual_majorant ell A hA
  obtain ⟨κc,hκc,hec⟩ := low_frequency_amplitude_angular_actual_regular ell A hA
  let κ := min κk (min κr κc)
  have hκ : 0<κ := lt_min hκk (lt_min hκr hκc)
  refine ⟨κ,B*D,hκ,mul_pos hB hD,?_⟩
  filter_upwards [hek,her,hec,self_mem_nhdsWithin] with ν hk hr hreg hν s hs him σ hσ hd
  change 0<ν at hν
  have hk' := hk s hs (him.trans (mul_le_mul_of_nonneg_right (min_le_left κk (min κr κc)) hν.le)) σ hσ hd
  have hr' := hr s hs (him.trans (mul_le_mul_of_nonneg_right
    ((min_le_right κk (min κr κc)).trans (min_le_left κr κc)) hν.le))
  have hc := hreg s hs (him.trans (mul_le_mul_of_nonneg_right
    ((min_le_right κk (min κr κc)).trans (min_le_right κr κc)) hν.le)) σ
  refine ⟨{
    kernel := lowFrequencyAmplitudeAngularInteraction ell s A σ
    row := fun X => ((continuous_const.mul ((hc.2.2.1 (max (-X) 0)).comp continuous_neg)).neg).mul
      (hc.1.comp continuous_neg)
    column := fun u => ((continuous_const.mul ((hc.2.2.2 (-u)).comp
      (continuous_neg.max continuous_const))).neg).mul continuous_const
    support := ?_
    bound := ?_},rfl⟩
  · intro X u hXu
    unfold lowFrequencyAmplitudeAngularInteraction lowFrequencyAmplitudeAngularPathKernel
    rw [low_frequency_amplitude_angular_kernel_zero ell s A σ
      ((neg_le_neg hXu).trans (le_max_left _ _))]
    simp
  · intro X u
    by_cases hu : -u ≤ max (-X) 0
    · unfold lowFrequencyAmplitudeAngularInteraction lowFrequencyAmplitudeAngularPathKernel
      rw [low_frequency_amplitude_angular_kernel_zero ell s A σ hu]
      simpa only [mul_zero,neg_zero,zero_mul,norm_zero] using
        norm_nonneg (lowFrequencyAmplitudeVerticalWeight (B*D) u)
    · have ht : 0 ≤ max (-X) 0 := le_max_right _ _
      have htu : max (-X) 0 ≤ -u := le_of_not_ge hu
      have hy : 0 ≤ -u := ht.trans htu
      have hdiff : 0 ≤ -u-max (-X) 0 := sub_nonneg.mpr htu
      have hkb := (hk' (max (-X) 0) (-u) ht).2
      rw [max_eq_left hdiff] at hkb
      have hrr := hr' (exteriorRayPoint A 0 σ (-u)) (by simp [exterior_ray_re])
      have himray : |(exteriorRayPoint A 0 σ (-u)).im|= -u := by
        rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hy,
          abs_of_nonpos (show u≤0 by linarith)]
      rw [himray] at hrr
      have hp : 0 < 1+(-u) := by linarith
      have hq : 0 < 1+u^2 := by positivity
      rw [lowFrequencyAmplitudeAngularInteraction,norm_mul,norm_neg,
        lowFrequencyAmplitudeVerticalWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (div_pos (mul_pos hB hD) hq)]
      calc
        _ ≤ (B*(-u-max (-X) 0))*(D/(1+(-u))^3) :=
          mul_le_mul hkb hrr (norm_nonneg _) (by positivity)
        _ ≤ (B*(1+(-u)))*(D/(1+(-u))^3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (show -u-max (-X) 0 ≤ 1+(-u) by linarith) hB.le) (by positivity)
        _ = (B*D)/(1+(-u))^2 := by field_simp [hp.ne']; ring
        _ ≤ (B*D)/(1+u^2) := by
          apply div_le_div_of_nonneg_left (mul_pos hB hD).le hq
          nlinarith

theorem low_frequency_amplitude_angular_actual_interaction_L1 (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ C : ℝ, 0<κ ∧ 0<C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        0 ≤ (damping s σ).re → ∀ X : ℝ,
          Integrable (lowFrequencyAmplitudeAngularInteraction ell s A σ X) ∧
          ‖∫ u : ℝ, lowFrequencyAmplitudeAngularInteraction ell s A σ X u‖ ≤
            ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C) := by
  obtain ⟨κ,C,hκ,hC,he⟩ := low_frequency_amplitude_angular_actual_ordered_kernel ell A hA
  refine ⟨κ,C,hκ,hC,he.mono ?_⟩
  intro ν hν s hs him σ hσ hd X
  obtain ⟨K,hK⟩ := hν s hs him σ hσ hd
  have h := (low_frequency_amplitude_ordered_operator K (low_frequency_amplitude_vertical_weight_integrable C)
    (continuous_const (y:=(1:ℂ))) (by norm_num : (0:ℝ)≤1) (fun u => by norm_num)).1 X
  simpa only [hK,mul_one,one_mul] using h

end RWZ
