import RWZ.LowFrequencyBranchFirstTaylorTwo

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Uniform NONZERO complex-frequency Taylor remainder of the SAME true
finite-kernel interaction. All analytic, polynomial and size conditions
are discharged internally. No physical first-remainder premise. -/
theorem actual_near_taylor_two (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ u : ℝ, 0 ≤ u → ∀ t ∈ Icc (0:ℝ) u, ∀ s : ℂ, ‖s‖ ≤ r/(1+u) →
        ‖interaction ell s A σ t u-interaction ell 0 A σ t u-
          s*deriv (fun w : ℂ => interaction ell w A σ t u) 0‖ ≤ D*‖s‖^2 := by
  obtain ⟨r1,C,hr1,hC,hbound⟩ := actual_near_interaction_bound ell hA
  obtain ⟨r2,hr2,hholo⟩ := actual_near_holomorphic ell hA
  let r0 := min r1 r2
  have hr0 : 0 < r0 := lt_min hr1 hr2
  refine ⟨r0/4,8*C/r0^2,by positivity,by positivity,?_⟩
  intro σ hσ u hu t ht s hs
  let radius := r0/(1+u)
  have hrad : 0 < radius := by dsimp [radius];positivity
  have hd : DifferentiableOn ℂ (fun w : ℂ => interaction ell w A σ t u) (Metric.ball 0 radius) :=
    (hholo σ hσ u hu t ht).mono (Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)))
  have hb : ∀ w : ℂ, ‖w‖ ≤ radius → ‖interaction ell w A σ t u‖ ≤ C/(1+u)^2 := by
    intro w hw
    apply hbound σ hσ u hu w (hw.trans ?_) t ht
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
  have hsmall : ‖s‖ ≤ radius/4 := by
    convert hs using 1
    dsimp [radius]
    ring
  have he := complex_taylor_two_bound hrad (by positivity : 0 ≤ C/(1+u)^2) hd hb hsmall
  have hconst : 8*(C/(1+u)^2)/radius^2=8*C/r0^2 := by
    dsimp [radius]
    field_simp [hr0.ne',show 1+u ≠ 0 by linarith]
  simpa only [hconst] using he

noncomputable def error (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  (lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u-
    lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u+
    (ν:ℂ)*deriv (fun s : ℂ => interaction ell s A σ t u) 0)*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u

theorem actual_nia_near_taylor_dictionary (ell : ℕ) (ν A σ t u : ℝ) (htu : t ≤ u) :
    error ell ν A σ t u=
      (interaction ell (-(ν:ℂ)) A σ t u-interaction ell 0 A σ t u-
        (-(ν:ℂ))*deriv (fun s : ℂ => interaction ell s A σ t u) 0)*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u := by
  have hval (η : ℝ) : interaction ell (-(η:ℂ)) A σ t u=
      lowFrequencyAmplitudeVerticalKernel ell η A σ t u*lowFrequencyAmplitudeVerticalR ell η A σ u := by
    unfold interaction
    rw [Frequency.actual_finite_kernel_dictionary ell η A σ t u htu]
    rfl
  have h0 : interaction ell 0 A σ t u=
      lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u := by
    simpa only [Complex.ofReal_zero,neg_zero] using hval 0
  rw [hval ν,h0]
  unfold error
  ring

/-- The same actual zero profile weights the near remainder. It is not
replaced by one at a finite anchor. Its bound follows from its actual
continuity and outgoing unit, both already proved from Volterra. -/
theorem actual_nia_weighted_near_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ u : ℝ, 0 ≤ u → ∀ t ∈ Icc (0:ℝ) u,
      ∀ ν : ℝ, 0 ≤ ν → ν ≤ r/(1+u) → ‖error ell ν A σ t u‖ ≤ D*ν^2 := by
  obtain ⟨r,D,hr,hD,he⟩ := actual_near_taylor_two ell hA
  obtain ⟨B,hB,hE⟩ := low_frequency_amplitude_continuous_right_bound
    (low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ)
    (by simpa only [norm_one] using (low_frequency_amplitude_zero_ratio_unit ell hell hA hσ).norm)
  refine ⟨r,D*B,hr,by positivity,?_⟩
  intro u hu t ht ν hν hsmall
  rw [actual_nia_near_taylor_dictionary ell ν A σ t u ht.2,norm_mul]
  have hnorm : ‖-(ν:ℂ)‖=ν := by simp [abs_of_nonneg hν]
  have hb := he σ hσ u hu t ht (-(ν:ℂ)) (by simpa only [hnorm] using hsmall)
  rw [hnorm] at hb
  calc
    _ ≤ (D*ν^2)*B := mul_le_mul hb (hE u hu) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RWZ.LowFrequencyBranchFirst.Near
