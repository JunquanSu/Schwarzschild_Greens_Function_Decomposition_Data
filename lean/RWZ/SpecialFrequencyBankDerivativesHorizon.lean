import RWZ.SpecialFrequencyBankDerivativesUP

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1400000

noncomputable def bankDerivativeHorizonSecond (X : ℝ) : ℂ → ℂ :=
  removableGerm (fun s => deriv (physicalRWCanonicalHorizon 6 s) X) (-4)
noncomputable def bankDerivativeHorizonState (X : ℝ) (s : ℂ) : RadialState :=
  (physicalRWLowerASGerm 6 8 X s,bankDerivativeHorizonSecond X s)

theorem bank_derivative_horizon_second_limit (X : ℝ) :
    Tendsto (fun s => deriv (physicalRWCanonicalHorizon 6 s) X)
      (𝓝[≠] (-4:ℂ)) (𝓝 (deriv (chFiniteField 6 8) X)) := by
  have hh := (continuous_snd.tendsto _).comp (full_kernel_rw_incoming_state_limit X)
  simpa only [full_kernel_incoming_rw,Function.comp_def] using hh

theorem bank_derivative_horizon_second_meromorphic (X : ℝ) :
    MeromorphicAt (fun s => deriv (physicalRWCanonicalHorizon 6 s) X) (-4) := by
  let d := physicalRWExpansion 6
  have hm := continued_horizon_meromorphic d.continuous d.w (horizonExpansionAnchor d) 8
    d.zero (by norm_num) d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X
  norm_num only [Nat.cast_ofNat] at hm
  have he : (fun s => deriv (physicalRWCanonicalHorizon 6 s) X) =
      fun s => continuedHorizonDerivative d.V d.w (horizonExpansionAnchor d) s X := by
    funext s
    exact (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv
  rw [he]
  exact hm.2

theorem bank_derivative_horizon_second_zero (X : ℝ) :
    Tendsto (fun s : ℂ => (s-(-4))*deriv (physicalRWCanonicalHorizon 6 s) X)
      (𝓝[≠] (-4:ℂ)) (𝓝 0) := by
  have hs := ((tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 (-4:ℂ)) (𝓝 (-4:ℂ))).mono_left
    (nhdsWithin_le_nhds (s:={(-4:ℂ)}ᶜ))).sub_const (-4:ℂ)
  simpa using hs.mul (bank_derivative_horizon_second_limit X)

theorem bank_derivative_horizon_second_analytic (X : ℝ) :
    AnalyticAt ℂ (bankDerivativeHorizonSecond X) (-4) :=
  removable_germ_analytic (bank_derivative_horizon_second_meromorphic X)
    (bank_derivative_horizon_second_zero X)

theorem bank_derivative_horizon_analytic (X : ℝ) :
    AnalyticAt ℂ (bankDerivativeHorizonState X) (-4) := by
  have h0 := removable_actual_rw_germ_analytic (by norm_num : (6:ℝ) ≤ 6) 8
    (by norm_num) (by norm_num [darbouxGamma]) X
  norm_num only [Nat.cast_ofNat] at h0
  exact h0.prod (bank_derivative_horizon_second_analytic X)

theorem bank_derivative_horizon_at_AS (X : ℝ) :
    bankDerivativeHorizonState X (-4) = (chFiniteField 6 8 X,deriv (chFiniteField 6 8) X) := by
  have hg := removable_germ_limit (bank_derivative_horizon_second_meromorphic X)
    (bank_derivative_horizon_second_zero X)
  have hh := tendsto_nhds_unique hg (bank_derivative_horizon_second_limit X)
  apply Prod.ext
  · dsimp [bankDerivativeHorizonState,chFiniteField]
    norm_num
  · exact hh

theorem bank_derivative_horizon_overlap (X : ℝ) {s : ℂ} (hs : s ≠ -4) :
    bankDerivativeHorizonState X s =
      ((ContinuedUP.incoming .axial 2 (by norm_num) s).value X,
        deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value X) := by
  rw [full_kernel_incoming_rw]
  apply Prod.ext
  · exact removable_actual_rw_germ_eq 6 8 X (by norm_num at hs ⊢; exact hs)
  · exact removable_germ_eq_off_point _ _ hs

end RWZ
#print axioms RWZ.bank_derivative_horizon_analytic
