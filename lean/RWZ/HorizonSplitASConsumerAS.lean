import RWZ.HorizonSplitASConsumerBasic

namespace RWZ.HorizonSplitASConsumer
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

noncomputable def fullASResidue (p : Parity) (ell : ℕ) (X Y : ℝ) : ℂ :=
  match p with
  | .axial => 0
  | .polar => waeZResidue ell X Y

noncomputable def directASResidue (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) : ℂ :=
  horizonDirectResidue (horizonArcExpansion p ell hell) (removableASIndex ell) X Y

theorem as_W_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun s => ContinuedUP.fullW p ell hell σ s)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (ghcActualW ell:ℂ)) := by
  cases p
  · exact wae_rw_W_limit ell hell hσ
  · exact wae_polar_W_limit ell hell hσ

theorem as_eventually_W_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ s in 𝓝[rayDampingDomain σ] (waeAS ell), ContinuedUP.fullW p ell hell σ s≠0 :=
  (as_W_limit p ell hell hσ).eventually
    (eventually_ne_nhds (Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)))

theorem actual_AS_full_weighted_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-waeAS ell)*ContinuedUP.green p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (fullASResidue p ell X Y)) := by
  cases p
  · exact weighted_of_finite_limit (tendsto_id.mono_left nhdsWithin_le_nhds)
      (wae_rw_green_limit ell hell hσ X Y)
  · exact wae_polar_green_residue ell hell hσ X Y

theorem actual_AS_direct_weighted_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-waeAS ell)*horizonDirectSplit (horizonArcExpansion p ell hell) s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (directASResidue p ell hell X Y)) := by
  have ht := horizon_direct_nia_residue (horizonArcExpansion p ell hell)
    (removableASIndex ell) (removable_as_index_positive ell hell) X Y
  have hu : Tendsto (fun s : ℂ => (s-waeAS ell)*
      horizonDirectSplit (horizonArcExpansion p ell hell) s X Y)
      (𝓝[≠] (waeAS ell)) (𝓝 (directASResidue p ell hell X Y)) := by
    simpa only [directASResidue,wae_as_resonant,neg_div,sub_neg_eq_add] using ht
  exact hu.mono_left (wae_bank_le_punctured ell σ)

/-- Actual coefficient-defined AS left reflection; the full polar pole
is retained. All W/nonresonance/connection guards are discharged. -/
theorem actual_AS_left_reflected_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-waeAS ell)*ReflectedLowerContours.leftKernel p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell))
      (𝓝 (fullASResidue p ell X Y-directASResidue p ell hell X Y)) := by
  have hneg : (waeAS ell).re<0 := by
    simp only [waeAS,Complex.neg_re,Complex.ofReal_re]
    exact neg_neg_of_pos (special_gamma_positive (multipole_L_bound ell hell))
  exact reflected_weighted_of_limits p ell hell σ hneg
    (as_eventually_W_nonzero p ell hell hσ) X Y
    (actual_AS_full_weighted_residue p ell hell hσ X Y)
    (actual_AS_direct_weighted_residue p ell hell σ X Y)

theorem direct_AS_RW_zero (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    directASResidue .axial ell hell X Y=0 := by
  unfold directASResidue horizonDirectResidue
  change physicalSourceResidue (physicalRWCoeff (multipoleL ell)) (removableASIndex ell)/
    (removableASIndex ell:ℂ)*_*_=0
  rw [(removable_integer_ell_obstruction_zero ell hell).2]
  simp

theorem actual_AS_RW_left_zero (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-waeAS ell)*ReflectedLowerContours.leftKernel .axial ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 0) := by
  simpa only [fullASResidue,direct_AS_RW_zero,sub_zero] using
    actual_AS_left_reflected_residue .axial ell hell hσ X Y

theorem full_AS_polar_residue_nonzero (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    fullASResidue .polar ell X Y≠0 := wae_polar_residue_nonzero ell hell X Y

end RWZ.HorizonSplitASConsumer
