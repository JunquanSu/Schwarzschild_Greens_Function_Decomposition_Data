import RWZ.LowFrequencyActualUP
import RWZ.StaticResolventLimit
import RWZ.ContinuedUPKernel

/-! Actual W-normalized UP value limit. This removes the unknown outgoing
amplitude; it is NOT the prescribed s^ell UP matching theorem. -/
namespace RWZ
open Set Filter GreenKernel
open scoped Topology

theorem low_frequency_actual_up_quotient_positive (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℝ} (hs : 0 < s) (X : ℝ) :
    ContinuedUP.value p ell σ (s:ℂ) X / ContinuedUP.fullW p ell hell σ (s:ℂ) =
      -(staticResolventHorizon p ell hell s X : ℂ)*
        (staticInfinityTail (staticResolventHorizon p ell hell s) X : ℂ) := by
  have hz : 0 < (s:ℂ).re := by simpa using hs
  have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hd : 0 ≤ (ExteriorJost.damping (s:ℂ) σ).re := by
    simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]
  rw [ContinuedUP.value_eq_UP_closed p ell hell hσ hz.le hn hd,
    ContinuedUP.fullW_closed_eq p ell hell hσ hz.le hn hd]
  exact static_resolvent_actual_right_reduction p ell hell hs X

/-- An actual amplitude-free low-frequency limit on both genuine banks
along the positive real axis. No matching limit is a premise. -/
theorem low_frequency_actual_up_quotient_limit (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun s : ℝ => ContinuedUP.value p ell σ (s:ℂ) X /
      ContinuedUP.fullW p ell hell σ (s:ℂ)) (𝓝[>] 0)
      (𝓝 (-((staticInfinityMode p ell X / staticInfinityNormalization ell : ℝ) : ℂ))) := by
  have hh := ((static_resolvent_horizon_local_limit p ell hell X).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)).ofReal
  have ht := (static_resolvent_inverse_tail_limit p ell hell X).ofReal
  have he : -(staticInfinityHorizon p ell X:ℂ)*
      (staticInfinityTail (staticInfinityHorizon p ell) X:ℂ) =
      -((staticInfinityMode p ell X/staticInfinityNormalization ell : ℝ):ℂ) := by
    unfold staticInfinityMode staticInfinityField
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne']
    ring
  rw [←he]
  apply (hh.neg.mul ht).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (low_frequency_actual_up_quotient_positive p ell hell hσ hs X).symm

theorem low_frequency_actual_up_first_quotient_positive (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℝ} (hs : 0 < s) (X : ℝ) :
    ContinuedUP.first p ell σ (s:ℂ) X / ContinuedUP.fullW p ell hell σ (s:ℂ) =
      1 / (ContinuedUP.incoming p ell hell (s:ℂ)).value X +
      (deriv (ContinuedUP.incoming p ell hell (s:ℂ)).value X /
        (ContinuedUP.incoming p ell hell (s:ℂ)).value X) *
      (ContinuedUP.value p ell σ (s:ℂ) X / ContinuedUP.fullW p ell hell σ (s:ℂ)) := by
  have hz : 0 < (s:ℂ).re := by simpa using hs
  have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hd : 0 ≤ (ExteriorJost.damping (s:ℂ) σ).re := by
    simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]
  have hw := ContinuedUP.fullW_closed_nonzero p ell hell hσ hz.le hn hd
  have hh : (ContinuedUP.incoming p ell hell (s:ℂ)).value X ≠ 0 := by
    rw [ContinuedUP.incoming_eq_IN_closed p ell hell hz.le hn]
    change complexHorizonIN (physicalPotential p ell) (s:ℂ) X ≠ 0
    rw [static_resolvent_horizon_cast p ell hell hs X]
    exact Complex.ofReal_ne_zero.mpr (static_resolvent_horizon_positive p ell hell hs X).ne'
  have h := ContinuedUP.fullW_at p ell hell σ (s:ℂ) X
  unfold wronskian at h
  field_simp [hw,hh]
  linear_combination -(ContinuedUP.fullW p ell hell σ (s:ℂ))*h

/-- Both rows of the actual W-normalized UP, for either positive-axis bank.
This is a real-positive projective limit, explicitly weaker than sector s^ell UP. -/
theorem low_frequency_actual_up_quotient_state_limit (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun s : ℝ =>
      (ContinuedUP.value p ell σ (s:ℂ) X / ContinuedUP.fullW p ell hell σ (s:ℂ),
        ContinuedUP.first p ell σ (s:ℂ) X / ContinuedUP.fullW p ell hell σ (s:ℂ)))
      (𝓝[>] 0)
      (𝓝 (-((staticInfinityMode p ell X/staticInfinityNormalization ell:ℝ):ℂ),
        -((deriv (staticInfinityMode p ell) X/staticInfinityNormalization ell:ℝ):ℂ))) := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) :=
    by
      have ht := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [Complex.ofReal_zero] using ht
  have hh := (low_frequency_actual_horizon_static_limit p ell hell X).comp ht
  change Tendsto (fun s : ℝ => ((ContinuedUP.incoming p ell hell (s:ℂ)).value X,
    deriv (ContinuedUP.incoming p ell hell (s:ℂ)).value X)) (𝓝[>] 0) _ at hh
  have hn : (staticInfinityHorizon p ell X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (static_resolvent_static_positive p ell hell X).ne'
  have hv := low_frequency_actual_up_quotient_limit p ell hell hσ X
  have hj := ((tendsto_const_nhds (x:=(1:ℂ))).div hh.fst_nhds hn).add
    ((hh.snd_nhds.div hh.fst_nhds hn).mul hv)
  have htarget : 1/(staticInfinityHorizon p ell X:ℂ) +
      (((deriv (staticInfinityHorizon p ell) X:ℝ):ℂ)/(staticInfinityHorizon p ell X:ℂ)) *
        (-((staticInfinityMode p ell X/staticInfinityNormalization ell:ℝ):ℂ)) =
      -((deriv (staticInfinityMode p ell) X/staticInfinityNormalization ell:ℝ):ℂ) := by
    have h := static_infinity_actual_wronskian p ell hell X
    have hc := congrArg (fun x : ℝ => (x:ℂ)) h
    push_cast at hc ⊢
    field_simp [hn,Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne']
    linear_combination (staticInfinityNormalization ell:ℂ)*hc
  rw [htarget] at hj
  apply hv.prodMk_nhds
  apply hj.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (low_frequency_actual_up_first_quotient_positive p ell hell hσ hs X).symm

end RWZ
