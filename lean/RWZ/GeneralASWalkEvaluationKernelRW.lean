import RWZ.GeneralASWalkEvaluationKernelHorizon

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual frequency-dependent whole W, not the raw resonant assignment. -/
theorem wae_rw_W_limit (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun s => ContinuedUP.fullW .axial ell hell σ s)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (ghcActualW ell:ℂ)) := by
  have hi := (wae_rw_incoming_state_limit ell hell 0).mono_left (wae_bank_le_punctured ell σ)
  have hu := wae_up_state_limit ell hell hσ 0
  have hi0 := (continuous_fst.tendsto _).comp hi
  have hi1 := (continuous_snd.tendsto _).comp hi
  have hu0 := (continuous_fst.tendsto _).comp hu
  have hu1 := (continuous_snd.tendsto _).comp hu
  have ht := (hi0.mul hu1).sub (hi1.mul hu0)
  have hw := ghc_actual_wronskian ell hell hσ 0
  rw [as_outgoing_actual_global_state ell hell hσ 0] at hw
  unfold wronskian at hw
  rw [←hw]
  convert ht using 1
  · funext s
    rw [ContinuedUP.fullW_at _ _ _ _ _ 0]
    dsimp [wronskian,ContinuedUP.value,ContinuedUP.first,Function.comp_def]
    ring
  · congr 1
    dsimp
    ring

noncomputable def waeRWValue (ell : ℕ) (X Y : ℝ) : ℂ :=
  chFiniteField (multipoleL ell) (removableASIndex ell) (min X Y)*
    asOutgoingReal ell (max X Y)/(ghcActualW ell:ℂ)

/-- General all-integer WHOLE actual RW Green bank limit. -/
theorem wae_rw_green_limit (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .axial ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (waeRWValue ell X Y)) := by
  have hi := (continuous_fst.tendsto _).comp
    ((wae_rw_incoming_state_limit ell hell (min X Y)).mono_left (wae_bank_le_punctured ell σ))
  have hu := (continuous_fst.tendsto _).comp (wae_up_state_limit ell hell hσ (max X Y))
  have ht := (hi.mul hu).div (wae_rw_W_limit ell hell hσ)
    (Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell))
  simpa only [ContinuedUP.green_quotient,waeRWValue,ContinuedUP.value] using ht

theorem wae_rw_both_banks (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .axial ell hell 1 s X Y)
      (𝓝[rayDampingDomain 1] (waeAS ell)) (𝓝 (waeRWValue ell X Y)) ∧
    Tendsto (fun s => ContinuedUP.green .axial ell hell (-1) s X Y)
      (𝓝[rayDampingDomain (-1)] (waeAS ell)) (𝓝 (waeRWValue ell X Y)) :=
  ⟨wae_rw_green_limit ell hell (Or.inl rfl) X Y,wae_rw_green_limit ell hell (Or.inr rfl) X Y⟩

theorem wae_rw_common_formula (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    waeRWValue ell X Y=
      (specialXi (multipoleL ell) (min X Y):ℂ)*(specialXi (multipoleL ell) (max X Y):ℂ)*
        (1+(ghcActualCH ell:ℂ)*(chIntegral (multipoleL ell) (min X Y):ℂ))*
        (1+(asOutgoingCO ell:ℂ)*(chIntegral (multipoleL ell) (max X Y):ℂ))/
          ((asOutgoingCO ell:ℂ)-(ghcActualCH ell:ℂ)) := by
  have hL := multipole_L_bound ell hell
  have hn : (removableASIndex ell:ℂ)≠0 := by exact_mod_cast (removable_as_index_positive ell hell).ne'
  have hb : (multipoleL ell:ℂ)-2≠0 := by exact_mod_cast (show multipoleL ell-2≠0 by linarith)
  have hp : (multipoleL ell:ℂ)+1≠0 := by exact_mod_cast (show multipoleL ell+1≠0 by linarith)
  have hpr : (1:ℂ)+(multipoleL ell:ℂ)≠0 := by simpa only [add_comm] using hp
  have ho : (asOutgoingCO ell:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (as_outgoing_co_nonzero ell hell)
  have hd : (asOutgoingCO ell:ℂ)-(ghcActualCH ell:ℂ)≠0 := by
    exact_mod_cast (sub_neg.mpr (wae_actual_comparison ell hell).1).ne
  rw [waeRWValue,ch_integer_ell_selection ell hell,ghc_actual_ch_real ell hell,
    as_outgoing_real_selection ell hell,chPhi,ghcActualW]
  push_cast
  field_simp [hn,hb,hp,hpr,ho,hd]
  <;> ring

end RWZ
