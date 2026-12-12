import RWZ.LowFrequencyBranchFirstZeroIntegral
import RWZ.LowFrequencyBranchFirstFreeMatching

namespace RWZ.LowFrequencyBranchFirst.Forcing
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def swapDensity (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
    (lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-lowFrequencyAmplitudeVerticalE ell ν A σ u)

/-- Far replacement of Enu by E0 consumes BOTH actual unit gains. It
does not infer a uniform first difference from separate o(1) limits. -/
theorem actual_swap_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t u : ℝ, 0 ≤ t → t ≤ u →
      ‖swapDensity ell ν A σ t u‖ ≤ C/(1+u)^3 := by
  obtain ⟨B,hB,hkernel⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  obtain ⟨D,hD,hres⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  obtain ⟨CN,hCN,hnew⟩ := actual_ratio_tail_gain ell hell hA hσ
  obtain ⟨CZ,hCZ,hzero⟩ := actual_zero_ratio_tail_gain ell hell hA hσ
  refine ⟨B*D*(CZ+CN),by positivity,?_⟩
  filter_upwards [hkernel,hres,hnew] with ν hk hr hn
  intro t u ht htu
  have hu : 0 ≤ u := ht.trans htu
  have hut : 0 ≤ u-t := sub_nonneg.mpr htu
  have hd : ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-lowFrequencyAmplitudeVerticalE ell ν A σ u‖ ≤
      (CZ+CN)/(1+u) := by
    have he : lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-lowFrequencyAmplitudeVerticalE ell ν A σ u=
        (lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1)-(lowFrequencyAmplitudeVerticalE ell ν A σ u-1) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hzero u hu) (hn u hu)).trans_eq (by ring))
  have hb := hk σ hσ t u ht
  rw [max_eq_left (sub_nonneg.mpr htu)] at hb
  unfold swapDensity
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (B*(u-t))*(D/(1+u)^3)*((CZ+CN)/(1+u)) :=
      mul_le_mul (mul_le_mul hb (hr u hu) (norm_nonneg _) (by positivity)) hd (norm_nonneg _) (by positivity)
    _ ≤ (B*(1+u))*(D/(1+u)^3)*((CZ+CN)/(1+u)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB.le) (by positivity)) (by positivity)
    _ = _ := by field_simp [show 1+u ≠ 0 by linarith];ring

theorem actual_swap_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, Continuous (swapDensity ell ν A σ t) := by
  filter_upwards [low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hk hreg
  intro t
  exact ((hk t).mul hreg.2.2.1).mul
    ((low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ).sub hreg.1)

theorem actual_swap_tail (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t T : ℝ, 0 ≤ t → t ≤ T →
      IntegrableOn (swapDensity ell ν A σ t) (Ioi T) ∧
      ‖∫ u : ℝ in Ioi T,swapDensity ell ν A σ t u‖ ≤ C*(1+Real.log (1+T)+1)/(1+T)^2 := by
  obtain ⟨C,hC,hbound⟩ := actual_swap_bound ell hell hA hσ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,actual_swap_continuous ell hell hA hσ] with ν hb hc
  intro t T ht htT
  have hT : 0 ≤ T := ht.trans htT
  have hw0 := Far.log_weight_cube_tail (by norm_num : (0:ℝ)≤1) hT
  let W := fun u : ℝ => C*((1+Real.log (1+u))/(1+u)^3)
  have hw : IntegrableOn W (Ioi T) := hw0.1.const_mul C
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T), ‖swapDensity ell ν A σ t u‖ ≤ W u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hT.trans hu.le
    calc
      _ ≤ C/(1+u)^3 := hb t u ht (htT.trans hu.le)
      _ ≤ W u := by
        dsimp [W]
        rw [←mul_div_assoc]
        have hlog : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hi := hw.mono' (hc t).aestronglyMeasurable.restrict hle
  refine ⟨hi,(norm_integral_le_of_norm_le hw hle).trans ?_⟩
  change (∫ u : ℝ in Ioi T,C*((1+Real.log (1+u))/(1+u)^3)) ≤ _
  rw [MeasureTheory.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hw0.2 hC.le).trans_eq (by ring)

theorem actual_matched_swap_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖∫ u : ℝ in Ioi (R^2),swapDensity ell (1/R^3) A σ t u‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,he⟩ := actual_swap_tail ell hell hA hσ
  have hlim := Far.matched_majorant_tendsto hC.le (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
  have hb : ∀ᶠ R : ℝ in atTop,
      0 ≤ R^3*‖∫ u : ℝ in Ioi (R^2),swapDensity ell (1/R^3) A σ t u‖ ∧
      R^3*‖∫ u : ℝ in Ioi (R^2),swapDensity ell (1/R^3) A σ t u‖ ≤ Far.matchedMajorant C 0 1 R := by
    filter_upwards [eventually_ge_atTop (1:ℝ),Far.cubic_frequency_tendsto.eventually he,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hh htR
    constructor
    · positivity
    · simpa only [Far.matchedMajorant,zero_mul,zero_div,add_zero] using
        mul_le_mul_of_nonneg_left (hh t (R^2) ht htR).2 (show 0 ≤ R^3 by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hlim

end RWZ.LowFrequencyBranchFirst.Forcing
