import RWZ.LowFrequencyAmplitudeOriginState

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_state_collinear {v q : RadialState} (hv : v ≠ 0)
    (hw : wronskian v.1 v.2 q.1 q.2=0) : ∃ C : ℂ, q=C • v := by
  dsimp only [wronskian] at hw
  by_cases h1 : v.1=0
  · have h2 : v.2 ≠ 0 := by
      intro h2
      exact hv (Prod.ext h1 h2)
    refine ⟨q.2/v.2,Prod.ext ?_ ?_⟩
    · change q.1=(q.2/v.2)*v.1
      rw [h1,mul_zero]
      rw [h1,zero_mul,zero_sub,neg_eq_zero] at hw
      exact (mul_eq_zero.mp hw).resolve_right h2
    · change q.2=(q.2/v.2)*v.2
      rw [div_mul_cancel₀ _ h2]
  · refine ⟨q.1/v.1,Prod.ext ?_ ?_⟩
    · change q.1=(q.1/v.1)*v.1
      rw [div_mul_cancel₀ _ h1]
    · change q.2=(q.1/v.1)*v.2
      field_simp [h1]
      linear_combination hw

theorem low_frequency_amplitude_static_state_ne_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    lowFrequencyActualStaticUPState p ell X ≠ 0 := by
  intro hz
  have h0 := congrArg Prod.fst hz
  have h1 := congrArg Prod.snd hz
  change (staticInfinityMode p ell X:ℂ)=0 at h0
  change ((deriv (staticInfinityMode p ell) X:ℝ):ℂ)=0 at h1
  have hr0 : staticInfinityMode p ell X=0 := Complex.ofReal_eq_zero.mp h0
  have hr1 : deriv (staticInfinityMode p ell) X=0 := Complex.ofReal_eq_zero.mp h1
  have hw := static_infinity_actual_wronskian p ell hell X
  rw [hr0,hr1,mul_zero,zero_mul,sub_self,eq_comm,neg_eq_zero] at hw
  exact (static_infinity_normalization_positive ell).ne' hw

/-- A physically derived common scalar places the actual negative-frequency
limit on the established static decaying solution line at every real X.
The scalar's nonvanishing is deliberately not asserted here. -/
theorem low_frequency_amplitude_actual_origin_static_line (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℂ, ∀ X : ℝ, lowFrequencyAmplitudeOriginState ell σ X=
      C • lowFrequencyActualStaticUPState .axial ell X := by
  have hw := low_frequency_amplitude_actual_origin_static_wronskian_zero ell hell hσ 1
  simp only [lowFrequencyAmplitudeOriginState,physical_radial_propagator_initial,
    ContinuousLinearMap.id_apply] at hw
  obtain ⟨C,hC⟩ := low_frequency_amplitude_state_collinear
    (low_frequency_amplitude_static_state_ne_zero .axial ell hell 1) hw
  refine ⟨C,fun X => ?_⟩
  rw [lowFrequencyAmplitudeOriginState,hC,map_smul,low_frequency_actual_static_up_transport .axial ell hell X]

end RWZ
