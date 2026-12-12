import RWZ.HorizonPhysicalModesBasic

namespace RWZ
open Real Filter MeasureTheory
open scoped Topology

/-- The actual positive-axis two-point envelope has a proved uniform error.
The large-N cutoff depends on the fixed potential mass, not on X or Y. -/
theorem horizon_mode_envelope_pair (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let P := horizonEnvelope (physicalPotential p ell) (N:ℝ) X*
        horizonEnvelope (physicalPotential p ell) (N:ℝ) Y
      1 ≤ P ∧ P ≤ 4 ∧ |P-1| ≤ 6*potentialMass (physicalPotential p ell)/(N:ℝ) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  let Q := potentialMass (physicalPotential p ell)
  have hQ : 0 ≤ Q := integral_nonneg (fun u => abs_nonneg _)
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ))
    atTop atTop).eventually_gt_atTop (max 0 (4*Q))] with N hN
  have hn : (0:ℝ) < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have h4 : 4*Q < (N:ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hsmall : Q < (N:ℝ) := by linarith
  have hlarge : 2*Q ≤ (N:ℝ) := by linarith
  have hx := (horizon_envelope_control hn hi (fun u => (hp u).le) hsmall).2 X
  have hy := (horizon_envelope_control hn hi (fun u => (hp u).le) hsmall).2 Y
  have ex := horizon_envelope_error hn hi (fun u => (hp u).le) hlarge X
  have ey := horizon_envelope_error hn hi (fun u => (hp u).le) hlarge Y
  have hfrac : 2*Q/(N:ℝ) ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hx2 : horizonEnvelope (physicalPotential p ell) (N:ℝ) X ≤ 2 := by
    have h := le_trans (le_abs_self _) ex; linarith
  have hy2 : horizonEnvelope (physicalPotential p ell) (N:ℝ) Y ≤ 2 := by
    have h := le_trans (le_abs_self _) ey; linarith
  dsimp only
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2)], ?_⟩
  rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)])]
  have heX : horizonEnvelope (physicalPotential p ell) (N:ℝ) X-1 ≤ 2*Q/(N:ℝ) :=
    le_trans (le_abs_self _) ex
  have heY : horizonEnvelope (physicalPotential p ell) (N:ℝ) Y-1 ≤ 2*Q/(N:ℝ) :=
    le_trans (le_abs_self _) ey
  have hmul := mul_le_mul_of_nonneg_right heX (show 0 ≤ horizonEnvelope
    (physicalPotential p ell) (N:ℝ) Y by linarith)
  have hmul2 := mul_le_mul_of_nonneg_left hy2 (div_nonneg (by positivity : 0 ≤ 2*Q) hn.le)
  change _ ≤ 6*Q/(N:ℝ)
  rw [show 6*Q/(N:ℝ) = (2*Q/(N:ℝ))*2+2*Q/(N:ℝ) by ring]
  linarith

/-- Actual signed coefficients and actual envelopes give a primitive
inverse-root bound for the numerator of each physical mode. -/
theorem horizon_mode_amplitude_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop,
      ‖horizonModeAmplitude p ell N X Y-(-1:ℂ)^N*horizonModeKappa p‖ ≤ E/sqrt (N:ℝ) := by
  obtain ⟨K,hK,hc⟩ := horizon_mode_coefficient_bound p ell hell
  let Q := potentialMass (physicalPotential p ell)
  have hQ : 0 ≤ Q := integral_nonneg (fun u => abs_nonneg _)
  refine ⟨4*K+6*Q*‖horizonModeKappa p‖, by positivity, ?_⟩
  filter_upwards [horizon_mode_envelope_pair p ell hell X Y,
    eventually_ge_atTop (2:ℕ)] with N hP hN
  dsimp only at hP
  let P := horizonEnvelope (physicalPotential p ell) (N:ℝ) X*
    horizonEnvelope (physicalPotential p ell) (N:ℝ) Y
  have hn : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0:ℝ) < (N:ℝ) := by linarith
  have hs : 0 < sqrt (N:ℝ) := sqrt_pos.mpr hn0
  have hsN : sqrt (N:ℝ) ≤ (N:ℝ) := sqrt_le_iff.mpr ⟨hn0.le,by nlinarith⟩
  have hnormP : ‖(P:ℂ)‖ = P := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [P]; linarith [hP.1])]
  have hnormb : ‖(-1:ℂ)^N*horizonModeKappa p‖ = ‖horizonModeKappa p‖ := by simp [norm_mul]
  have he : horizonModeAmplitude p ell N X Y-(-1:ℂ)^N*horizonModeKappa p =
      (horizonModeCoefficient p ell N-(-1:ℂ)^N*horizonModeKappa p)*(P:ℂ)+
        ((-1:ℂ)^N*horizonModeKappa p)*((P:ℂ)-1) := by
    dsimp [horizonModeAmplitude,P]; push_cast; ring
  rw [he]
  calc
    _ ≤ ‖horizonModeCoefficient p ell N-(-1:ℂ)^N*horizonModeKappa p‖*P+
        ‖horizonModeKappa p‖*|P-1| := by
      simpa [norm_mul,hnormP,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs] using norm_add_le
          ((horizonModeCoefficient p ell N-(-1:ℂ)^N*horizonModeKappa p)*(P:ℂ))
          (((-1:ℂ)^N*horizonModeKappa p)*((P:ℂ)-1))
    _ ≤ (K/sqrt (N:ℝ))*4+‖horizonModeKappa p‖*(6*Q/(N:ℝ)) := by
      exact add_le_add (mul_le_mul (hc N hN) hP.2.1 (by dsimp [P]; linarith [hP.1])
        (div_nonneg hK hs.le)) (mul_le_mul_of_nonneg_left hP.2.2 (norm_nonneg _))
    _ ≤ (K/sqrt (N:ℝ))*4+‖horizonModeKappa p‖*(6*Q/sqrt (N:ℝ)) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hs hsN) (norm_nonneg _)) _
    _ = _ := by ring

/-- The root denominator tends to infinity along the actual integer lattice. -/
theorem horizon_mode_sqrt_atTop :
    Tendsto (fun N : ℕ => sqrt (N:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ))
    atTop atTop).eventually_ge_atTop ((max B 0)^2)] with N hN
  calc
    B ≤ max B 0 := le_max_left _ _
    _ = sqrt ((max B 0)^2) := (sqrt_sq (le_max_right _ _)).symm
    _ ≤ sqrt (N:ℝ) := sqrt_le_sqrt hN

/-- Nonzero limiting numerator magnitude, derived from the actual error bound. -/
theorem horizon_mode_amplitude_norm_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) :
    Tendsto (fun N => ‖horizonModeAmplitude p ell N X Y‖) atTop
      (𝓝 ‖horizonModeKappa p‖) := by
  obtain ⟨E,hE,he⟩ := horizon_mode_amplitude_error p ell hell X Y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun N => norm_nonneg _))
  · filter_upwards [he] with N hN
    have hb : ‖(-1:ℂ)^N*horizonModeKappa p‖ = ‖horizonModeKappa p‖ := by simp [norm_mul]
    have hi : |‖horizonModeAmplitude p ell N X Y‖-‖horizonModeKappa p‖| ≤
        ‖horizonModeAmplitude p ell N X Y-(-1:ℂ)^N*horizonModeKappa p‖ := by
      simpa only [hb] using
        abs_norm_sub_norm_le (horizonModeAmplitude p ell N X Y) ((-1:ℂ)^N*horizonModeKappa p)
    simpa only [Real.norm_eq_abs] using hi.trans hN
  · exact tendsto_const_nhds.div_atTop horizon_mode_sqrt_atTop

theorem horizon_mode_amplitude_two_sided (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ‖horizonModeKappa p‖/2 ≤ ‖horizonModeAmplitude p ell N X Y‖ ∧
      ‖horizonModeAmplitude p ell N X Y‖ ≤ ‖horizonModeKappa p‖+1 := by
  have ht := horizon_mode_amplitude_norm_limit p ell hell X Y
  have hκ := horizon_mode_kappa_pos p
  filter_upwards [ht.eventually (lt_mem_nhds (show ‖horizonModeKappa p‖/2 <
      ‖horizonModeKappa p‖ by linarith)),
    ht.eventually (gt_mem_nhds (show ‖horizonModeKappa p‖ < ‖horizonModeKappa p‖+1 by linarith))]
    with N hlow hhigh
  exact ⟨hlow.le,hhigh.le⟩

/-- Actual complex radial modes eventually have this exact real exponential
normal form. Finite exceptional indices are not replaced by this formula. -/
theorem horizon_physical_mode_norm (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ‖horizonPhysicalMode p ell N X Y eps T‖ =
        ‖horizonModeAmplitude p ell N X Y‖/(N:ℝ)*exp ((X+Y+eps*T)/2*(N:ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ))
    atTop atTop).eventually_gt_atTop (max 0 (2*potentialMass (physicalPotential p ell)))]
    with N hN
  have hn : (0:ℝ) < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hnNat : 0 < N := by exact_mod_cast hn
  have hl : potentialMass (physicalPotential p ell) < (N:ℝ)/2 := by
    have hh := lt_of_le_of_lt (le_max_right _ _) hN; linarith
  rw [horizon_physical_mode_reduction p ell hell N hnNat hl]
  simp only [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  congr 2
  ring

end RWZ
