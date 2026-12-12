import RWZ.LowFrequencyBranchFirstNearTaylor

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

theorem actual_weighted_first_continuousOn (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ContinuousOn (fun u : ℝ => deriv (fun s : ℂ => interaction ell s A σ t u) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (Ici t) := by
  have hc := (actual_log_density_continuous (σ:=σ) hA).add
    (Frequency.actual_full_first_remainder_continuous ell hell hA hσ t)
  apply hc.continuousOn.congr
  intro u hu
  exact Frequency.actual_interaction_first_decomposition ell hell hA hσ t u hu

theorem actual_near_error_interval_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t T : ℝ, t ≤ T →
      IntervalIntegrable (error ell ν A σ t) volume t T := by
  filter_upwards [low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hK hreg
  intro t T htT
  have hE := low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ
  have hnow := ((hK t).mul hreg.2.2.1).mul hE
  have hzero := (((low_frequency_amplitude_vertical_zero_kernel_regular ell (σ:=σ) hA).1 t).mul
    (low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA)).mul hE
  have hD := (actual_weighted_first_continuousOn ell hell hA hσ t).mono
    (show Icc t T ⊆ Ici t from fun _ h => h.1)
  have hcv : ContinuousOn (fun _u : ℝ => (ν:ℂ)) (Icc t T) := continuousOn_const
  have hc := (hnow.sub hzero).continuousOn.add (hcv.mul hD)
  have herr : ContinuousOn (error ell ν A σ t) (Icc t T) := by
    apply hc.congr
    intro u _hu
    unfold error
    ring
  exact herr.intervalIntegrable_of_Icc htT

theorem cubic_matching_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ (1/R^3)*(1+R^2) ≤ r := by
  have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun R : ℝ => (R⁻¹)^3) atTop (𝓝 0) := by simpa only [zero_pow (by norm_num : 3≠0)] using hinv.pow 3
  have hs : Tendsto (fun R : ℝ => (R⁻¹)^3+R⁻¹) atTop (𝓝 0) := by simpa only [add_zero] using h3.add hinv
  filter_upwards [eventually_ge_atTop (1:ℝ),hs.eventually (eventually_le_nhds hr)] with R hR hh
  refine ⟨hR,?_⟩
  have hR0 : R ≠ 0 := by linarith
  convert hh using 1
  field_simp [hR0]
  ring

/-- Actual E0-weighted NONZERO-frequency near remainder, after ordinary
finite integration, is o(nu) at the SAME scale as the frozen far packet.
The kernel and residual are both differentiated; s=-nu gives the PLUS
nu times the complex-s first derivative inside `error`. -/
theorem actual_matched_near_error_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖∫ u in t..R^2,error ell (1/R^3) A σ t u‖) atTop (𝓝 0) := by
  obtain ⟨r,D,hr,hD,herror⟩ := actual_nia_weighted_near_bound ell hell hA hσ
  have hb : ∀ᶠ R : ℝ in atTop,
      0 ≤ R^3*‖∫ u in t..R^2,error ell (1/R^3) A σ t u‖ ∧
      R^3*‖∫ u in t..R^2,error ell (1/R^3) A σ t u‖ ≤ D/R := by
    filter_upwards [cubic_matching_small hr,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR htR
    have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR.1
    have hν : 0 ≤ 1/R^3 := by positivity
    have hbound : ∀ u ∈ Ι t (R^2), ‖error ell (1/R^3) A σ t u‖ ≤ D*(1/R^3)^2 := by
      intro u hu
      rw [uIoc_of_le htR] at hu
      have hu0 : 0 ≤ u := ht.trans hu.1.le
      apply herror u hu0 t ⟨ht,hu.1.le⟩ (1/R^3) hν
      apply (le_div_iff₀ (by linarith : 0 < 1+u)).mpr
      exact (mul_le_mul_of_nonneg_left (add_le_add_left hu.2 1) hν).trans hR.2
    constructor
    · positivity
    · have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [abs_of_nonneg (sub_nonneg.mpr htR)] at hi
      calc
        _ ≤ R^3*(D*(1/R^3)^2*(R^2-t)) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ ≤ R^3*(D*(1/R^3)^2*R^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith : R^2-t ≤ R^2) (by positivity)) (by positivity)
        _ = D/R := by field_simp [hR0.ne'];ring
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (by simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul D)

end RWZ.LowFrequencyBranchFirst.Near
