import RWZ.LowFrequencyAmplitudeApproach

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_static_state_ne_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    lowFrequencyActualStaticUPState p ell X ≠ 0 := by
  intro hz
  have hv : (staticInfinityMode p ell X:ℂ)=0 := congrArg Prod.fst hz
  have hd : (((deriv (staticInfinityMode p ell) X:ℝ):ℂ))=0 := congrArg Prod.snd hz
  have hvr : staticInfinityMode p ell X=0 := Complex.ofReal_eq_zero.mp hv
  have hdr : deriv (staticInfinityMode p ell) X=0 := Complex.ofReal_eq_zero.mp hd
  have hw := static_infinity_actual_wronskian p ell hell X
  rw [hvr,hdr,mul_zero,zero_mul,sub_zero] at hw
  have := static_infinity_normalization_positive ell
  linarith

/-- The actual state limit is nonzero, for every finite observer and parity.
This rejects a vacuous target-zero mutation using the static Wronskian. -/
theorem low_frequency_amplitude_actual_positive_not_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    ¬ Tendsto (fun s : ℝ => (s:ℂ)^ell • ContinuedUP.state p ell σ (s:ℂ) X) (𝓝[>] 0) (𝓝 0) := by
  intro hz
  have he := tendsto_nhds_unique (low_frequency_amplitude_actual_positive_state p ell hell hσ X) hz
  exact (smul_ne_zero (show lowFrequencyActualUPConstant ell ≠ 0 from by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne')
      (low_frequency_amplitude_static_state_ne_zero p ell hell X)) he

theorem low_frequency_amplitude_actual_ell2_rw_positive (X : ℝ) :
    Tendsto (fun s : ℝ => (s:ℂ)^2 • ContinuedUP.state .axial 2 1 (s:ℂ) X) (𝓝[>] 0)
      (𝓝 ((3:ℂ) • lowFrequencyActualStaticUPState .axial 2 X)) := by
  simpa only [lowFrequencyActualUPConstant,show Nat.doubleFactorial (2*2-1)=3 by decide] using
    low_frequency_amplitude_actual_positive_state .axial 2 (by decide) (σ:=1) (Or.inl rfl) X

theorem low_frequency_amplitude_actual_ell2_z_positive (X : ℝ) :
    Tendsto (fun s : ℝ => (s:ℂ)^2 • ContinuedUP.state .polar 2 (-1) (s:ℂ) X) (𝓝[>] 0)
      (𝓝 ((3:ℂ) • lowFrequencyActualStaticUPState .polar 2 X)) := by
  simpa only [lowFrequencyActualUPConstant,show Nat.doubleFactorial (2*2-1)=3 by decide] using
    low_frequency_amplitude_actual_positive_state .polar 2 (by decide) (σ:= -1) (Or.inr rfl) X

end RWZ
