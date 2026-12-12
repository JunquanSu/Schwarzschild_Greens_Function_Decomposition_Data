import RWZ.LowFrequencyAmplitudeBankFactor

namespace RWZ
open Set Filter ExteriorJost GreenKernel
open scoped Topology

noncomputable def lowFrequencyAmplitudeOriginOppositeW (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s : ℂ) : ℂ :=
  wronskian (ContinuedUP.value p ell (-σ) (-s) 1) (ContinuedUP.first p ell (-σ) (-s) 1)
    ((ContinuedUP.incoming p ell hell s).value 1) (deriv (ContinuedUP.incoming p ell hell s).value 1)

theorem low_frequency_amplitude_origin_oppositeW_at (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s : ℂ) (X : ℝ) :
    lowFrequencyAmplitudeOriginOppositeW p ell hell σ s=
      wronskian (ContinuedUP.value p ell (-σ) (-s) X) (ContinuedUP.first p ell (-σ) (-s) X)
        ((ContinuedUP.incoming p ell hell s).value X) (deriv (ContinuedUP.incoming p ell hell s).value X) := by
  let H := ContinuedUP.incoming p ell hell s
  let f := fun Y : ℝ => wronskian (ContinuedUP.value p ell (-σ) (-s) Y)
    (ContinuedUP.first p ell (-σ) (-s) Y) (H.value Y) (deriv H.value Y)
  have hd (Y : ℝ) : HasDerivAt f 0 Y := by
    have hup := ContinuedUP.first_hasDerivAt p ell hell (-σ) (-s) Y
    simp only [neg_sq] at hup
    have h := ((ContinuedUP.value_hasDerivAt p ell hell (-σ) (-s) Y).mul (H.hasDeriv_first Y)).sub
      ((H.hasDeriv_value Y).mul hup)
    convert h using 1
    dsimp [f,wronskian]
    ring
  have hc := is_const_of_deriv_eq_zero (fun Y => (hd Y).differentiableAt) (fun Y => (hd Y).deriv) X 1
  exact hc.symm

/-- Actual incoming state in the SAME physical global right basis.
The basis W=-2s is derived, not a full-W nonzero assumption. -/
theorem low_frequency_amplitude_origin_actual_right_connection (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ= -1) (hs : s≠0) (hd : 0≤(damping s σ).re) (X : ℝ) :
    (ContinuedUP.incoming p ell hell s).value X=
      (ContinuedUP.fullW p ell hell σ s/(-2*s))*ContinuedUP.value p ell (-σ) (-s) X+
        (lowFrequencyAmplitudeOriginOppositeW p ell hell σ s/(-2*s))*ContinuedUP.value p ell σ s X := by
  have hb := ContinuedUP.global_basis_W p ell hell hσ hs hd X
  have hc := (RightJost.cramer_state _ _ _ _ ((ContinuedUP.incoming p ell hell s).value X)
    (deriv (ContinuedUP.incoming p ell hell s).value X) _
      (mul_ne_zero (by norm_num : (-2:ℂ)≠0) hs) hb).1
  rw [←ContinuedUP.fullW_at p ell hell σ s X,←low_frequency_amplitude_origin_oppositeW_at p ell hell σ s X] at hc
  exact hc

noncomputable def lowFrequencyAmplitudeOriginRightReflected (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  (lowFrequencyAmplitudeOriginOppositeW p ell hell σ s/ContinuedUP.fullW p ell hell σ s)*
    ContinuedUP.value p ell σ s X*ContinuedUP.value p ell σ s Y/(-2*s)

theorem low_frequency_amplitude_origin_split_algebra (H D U V W B C : ℂ)
    (hW : W≠0) (hC : C≠0) (hc : H=(W/C)*D+(B/C)*U) :
    H*V/W=D*V/C+(B/W)*U*V/C := by
  have hc' := hc
  field_simp [hC] at hc'
  field_simp [hW,hC]
  linear_combination V*C*W*hc'

theorem low_frequency_amplitude_origin_actual_right_split (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ= -1) (hs : s≠0) (hd : 0≤(damping s σ).re)
    (hW : ContinuedUP.fullW p ell hell σ s≠0) (X Y : ℝ) :
    ContinuedUP.green p ell hell σ s X Y=lowFrequencyAmplitudeOriginRightDirect p ell σ s X Y+
      lowFrequencyAmplitudeOriginRightReflected p ell hell σ s X Y := by
  have hc := low_frequency_amplitude_origin_actual_right_connection p ell hell hσ hs hd (min X Y)
  have he := low_frequency_amplitude_origin_split_algebra _ _ _ (ContinuedUP.value p ell σ s (max X Y)) _ _ _ hW
    (mul_ne_zero (by norm_num : (-2:ℂ)≠0) hs) hc
  have hxy : ContinuedUP.value p ell σ s (min X Y)*ContinuedUP.value p ell σ s (max X Y)=
      ContinuedUP.value p ell σ s X*ContinuedUP.value p ell σ s Y := by
    rcases le_total X Y with h|h <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,mul_comm]
  rw [ContinuedUP.green_quotient]
  dsimp [lowFrequencyAmplitudeOriginRightDirect,lowFrequencyAmplitudeOriginRightReflected]
  calc
    _ = _ := he
    _ = _ := by
      have hx := congrArg (fun z : ℂ => (lowFrequencyAmplitudeOriginOppositeW p ell hell σ s/
        ContinuedUP.fullW p ell hell σ s)*z/(-2*s)) hxy
      linear_combination hx

/-- No fullW safeguard remains in this physical origin consumer. -/
theorem low_frequency_amplitude_bank_actual_right_split (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) : ∀ᶠ s : ℂ in lowFrequencyAmplitudeBankFilter σ,
      ContinuedUP.green p ell hell σ s X Y=lowFrequencyAmplitudeOriginRightDirect p ell σ s X Y+
        lowFrequencyAmplitudeOriginRightReflected p ell hell σ s X Y := by
  filter_upwards [low_frequency_amplitude_bank_actual_fullW_eventually_ne_zero p ell hell hσ,
    self_mem_nhdsWithin] with s hW hs
  exact low_frequency_amplitude_origin_actual_right_split p ell hell hσ hs.1 hs.2 hW X Y

end RWZ
