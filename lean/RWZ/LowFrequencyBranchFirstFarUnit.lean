import RWZ.LowFrequencyBranchFirstFarCutoff

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_free_ray_bound (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ, 0 ≤ t → t ≤ u →
        ‖freeRayKernel ell (-(ν:ℂ)) A σ t u‖ ≤ C*(1+u)*(L+Real.log (1+u)) := by
  obtain ⟨B,hB,hkernel⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  obtain ⟨C0,C1,L,hC0,hC1,hL,herror⟩ := actual_kernel_error_bound ell A hA
  refine ⟨B+C0+C1,L+1,by positivity,by positivity,?_⟩
  have hν1 : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hkernel,herror,hν1] with ν hν hk he hνle
  intro σ hσ t u ht htu
  have hν0 : 0 ≤ ν := le_of_lt hν
  have hu : 0 ≤ u := ht.trans htu
  have hut : 0 ≤ u-t := sub_nonneg.mpr htu
  let S := L+1+Real.log (1+u)
  have hlogu : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
  have hlogt : 0 ≤ Real.log (1+t) := Real.log_nonneg (by linarith)
  have hS : 1 ≤ S := by dsimp [S];linarith
  have hkb := hk σ hσ t u ht
  rw [max_eq_left hut] at hkb
  have hn : ‖freeRayKernel ell (-(ν:ℂ)) A σ t u‖ ≤
      ‖lowFrequencyAmplitudeVerticalKernel ell ν A σ t u‖+
        ‖lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-freeRayKernel ell (-(ν:ℂ)) A σ t u‖ := by
    have hh := norm_sub_le (lowFrequencyAmplitudeVerticalKernel ell ν A σ t u)
      (lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-freeRayKernel ell (-(ν:ℂ)) A σ t u)
    simpa only [sub_sub_cancel] using hh
  have h1 : B*(u-t) ≤ B*(1+u)*S := by
    calc
      _ ≤ B*(1+u) := mul_le_mul_of_nonneg_left (by linarith) hB.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hS
  have h2 : C0*(Real.log (1+u)-Real.log (1+t)) ≤ C0*(1+u)*S := by
    calc
      _ ≤ C0*S := mul_le_mul_of_nonneg_left (by dsimp[S];linarith) hC0.le
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC0.le hu) (show 0≤S by linarith)]
  have h3 : C1*ν*(u-t)*(L+Real.log (1+u)) ≤ C1*(1+u)*S := by
    apply mul_le_mul
    · calc
        _ ≤ C1*(u-t) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC1.le hνle) hut
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC1.le
    · dsimp[S];linarith
    · positivity
    · positivity
  exact hn.trans ((add_le_add hkb (he σ hσ t u ht htu)).trans
    (by change _ ≤ (B+C0+C1)*(1+u)*S; nlinarith))

noncomputable def unitErrorIntegrand (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  freeRayKernel ell (-(ν:ℂ)) A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
    (lowFrequencyAmplitudeVerticalE ell ν A σ u-1)

/-- Replacing the actual Jost ratio by its derived far-end unit has a
controlled error. Unit normalization is not supplied as a fitted premise. -/
theorem actual_unit_error_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t u : ℝ, 0 ≤ t → t ≤ u →
        ‖unitErrorIntegrand ell ν A σ t u‖ ≤ C*(L+Real.log (1+u))/(1+u)^3 := by
  obtain ⟨K,L,hK,hL,hkernel⟩ := actual_free_ray_bound ell A hA
  obtain ⟨D,hD,hR⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  obtain ⟨E,hE,hJost⟩ := actual_ratio_tail_gain ell hell hA hσ
  refine ⟨K*D*E,L,by positivity,hL,?_⟩
  filter_upwards [hkernel,hR,hJost] with ν hk hr he
  intro t u ht htu
  have hu : 0 ≤ u := ht.trans htu
  have hlog : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
  unfold unitErrorIntegrand
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (K*(1+u)*(L+Real.log (1+u)))*(D/(1+u)^3)*(E/(1+u)) :=
      mul_le_mul (mul_le_mul (hk σ hσ t u ht htu) (hr u hu) (norm_nonneg _) (by positivity))
        (he u hu) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [show 1+u≠0 by linarith];ring

theorem actual_unit_error_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, Continuous (unitErrorIntegrand ell ν A σ t) := by
  filter_upwards [low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ,
    actual_kernel_error_row_continuous ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hk he hreg
  intro t
  have hf : Continuous (freeRayKernel ell (-(ν:ℂ)) A σ t) :=
    ((hk t).sub (he t)).congr (fun u => by ring)
  exact (hf.mul hreg.2.2.1).mul (hreg.1.sub continuous_const)

theorem actual_unit_tail_error (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t T : ℝ, 0 ≤ t → t ≤ T →
        IntegrableOn (unitErrorIntegrand ell ν A σ t) (Ioi T) ∧
        ‖∫ u : ℝ in Ioi T,unitErrorIntegrand ell ν A σ t u‖ ≤ C*(L+Real.log (1+T)+1)/(1+T)^2 := by
  obtain ⟨C,L,hC,hL,hbound⟩ := actual_unit_error_bound ell hell hA hσ
  refine ⟨C,L,hC,hL,?_⟩
  filter_upwards [hbound,actual_unit_error_continuous ell hell hA hσ] with ν hb hc
  intro t T ht htT
  have hT : 0 ≤ T := ht.trans htT
  have hw := log_weight_cube_tail hL.le hT
  have hiW := hw.1.const_mul C
  have hb' : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T), ‖unitErrorIntegrand ell ν A σ t u‖ ≤
      C*((L+Real.log (1+u))/(1+u)^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [mul_div_assoc] using hb t u ht (htT.trans hu.le)
  have hi := hiW.mono' (hc t).aestronglyMeasurable.restrict hb'
  refine ⟨hi,(norm_integral_le_of_norm_le hiW hb').trans ?_⟩
  rw [MeasureTheory.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hw.2 hC.le).trans_eq (by ring)

theorem actual_matched_unit_error_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖∫ u : ℝ in Ioi (R^2),unitErrorIntegrand ell (1/R^3) A σ t u‖) atTop (𝓝 0) := by
  obtain ⟨C,L,hC,hL,he⟩ := actual_unit_tail_error ell hell hA hσ
  have hlim := matched_majorant_tendsto hC.le (le_refl (0:ℝ)) hL.le
  have hb : ∀ᶠ R : ℝ in atTop, 0 ≤ R^3*‖∫ u : ℝ in Ioi (R^2),unitErrorIntegrand ell (1/R^3) A σ t u‖ ∧
      R^3*‖∫ u : ℝ in Ioi (R^2),unitErrorIntegrand ell (1/R^3) A σ t u‖ ≤ matchedMajorant C 0 L R := by
    filter_upwards [eventually_ge_atTop (1:ℝ),cubic_frequency_tendsto.eventually he,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hdata htR
    constructor
    · positivity
    · simpa only [matchedMajorant,zero_mul,zero_div,add_zero] using
        mul_le_mul_of_nonneg_left (hdata t (R^2) ht htR).2 (show 0≤R^3 by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hlim

end RWZ.LowFrequencyBranchFirst.Far
