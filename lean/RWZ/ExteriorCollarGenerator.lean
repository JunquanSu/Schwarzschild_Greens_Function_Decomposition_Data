import RWZ.ExteriorCollarIntegral

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Metric Complex
open scoped Topology

def nonzeroFrequency : Set ℂ := {s | s ≠ 0}
theorem nonzero_frequency_open : IsOpen nonzeroFrequency := isOpen_ne

noncomputable def descentGenerator (p : Parity) (ell : ℕ) (h B sig : ℝ) (s : ℂ) :
    ℝ → (RadialState →L[ℂ] RadialState) :=
  horizonMonodromyGenerator (descentK s sig) (descentWeight p ell h B sig s)

theorem descent_generator_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B sig : ℝ) (s : ℂ) : Continuous (descentGenerator p ell h B sig s) :=
  horizon_monodromy_generator_continuous _ (descent_weight_continuous p ell hell hh B sig s)

theorem descent_generator_parameter (p : Parity) (ell : ℕ) (h B sig t : ℝ) :
    DifferentiableOn ℂ (fun s => descentGenerator p ell h B sig s t) nonzeroFrequency := by
  intro s hs
  change s ≠ 0 at hs
  unfold descentGenerator horizonMonodromyGenerator descentK descentWeight
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := assumption)

theorem swap_norm : ‖horizonMonodromySwap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change max ‖v.2‖ ‖v.1‖ ≤ 1*max ‖v.1‖ ‖v.2‖
  rw [one_mul,max_comm]

theorem potential_state_norm : ‖radialPotentialState‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change max ‖(0:ℂ)‖ ‖v.1‖ ≤ 1*max ‖v.1‖ ‖v.2‖
  rw [norm_zero,one_mul]
  exact max_le (le_trans (norm_nonneg _) (le_max_left _ _)) (le_max_left _ _)

theorem descent_generator_bound (p : Parity) (ell : ℕ) (h B : ℝ) {sig : ℝ}
    (hsig : sig = 1 ∨ sig = -1) (s : ℂ) (t : ℝ) :
    ‖descentGenerator p ell h B sig s t‖ ≤
      ‖s‖+‖descentPotential p ell h B sig t‖*‖s⁻¹‖ := by
  have hk : ‖descentK s sig‖ = ‖s‖ := by
    rw [descentK,norm_mul,ExteriorJost.speed_norm hsig,one_mul]
  have hw : ‖descentWeight p ell h B sig s t‖ = ‖descentPotential p ell h B sig t‖*‖s⁻¹‖ := by
    rw [descentWeight,norm_div,norm_mul,ExteriorJost.speed_norm hsig,one_mul,norm_inv,div_eq_mul_inv]
  unfold descentGenerator horizonMonodromyGenerator
  calc
    _ ≤ ‖descentK s sig • horizonMonodromySwap‖+‖descentWeight p ell h B sig s t • radialPotentialState‖ := norm_add_le _ _
    _ ≤ ‖descentK s sig‖*1+‖descentWeight p ell h B sig s t‖*1 := by
      rw [_root_.norm_smul (descentK s sig) horizonMonodromySwap,
        _root_.norm_smul (descentWeight p ell h B sig s t) radialPotentialState]
      exact add_le_add (mul_le_mul_of_nonneg_left swap_norm (norm_nonneg _))
        (mul_le_mul_of_nonneg_left potential_state_norm (norm_nonneg _))
    _ = _ := by rw [hk,hw]; ring

theorem descent_generator_disk_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B : ℝ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1)
    {w : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall w (2*r) ⊆ nonzeroFrequency) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ closedBall w (2*r), ∀ t ∈ uIcc 0 T,
      ‖descentGenerator p ell h B sig s t‖ ≤ K := by
  have hinv : ContinuousOn (fun s : ℂ => s⁻¹) (closedBall w (2*r)) :=
    continuousOn_id.inv₀ (fun s hs => hball hs)
  obtain ⟨M,hM,hm⟩ := ExteriorJost.compact_complex_bound (isCompact_closedBall w (2*r))
    ⟨w,mem_closedBall_self (by positivity)⟩ (fun s : ℂ => s⁻¹) hinv
  have hc := (descent_potential_continuous p ell hell hh B sig).norm
  obtain ⟨D,hD⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨‖w‖+2*r+max 0 D*M,by positivity,?_⟩
  intro s hs t ht
  have hsn : ‖s‖ ≤ ‖w‖+2*r := by
    have hd : ‖s-w‖ ≤ 2*r := by simpa only [mem_closedBall,dist_eq_norm] using hs
    have hn := norm_add_le (s-w) w
    rw [sub_add_cancel] at hn
    linarith
  have hQ : ‖descentPotential p ell h B sig t‖ ≤ max 0 D := (hD ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  exact (descent_generator_bound p ell h B hsig s t).trans
    (add_le_add hsn (mul_le_mul hQ (hm s hs) (norm_nonneg _) (le_max_left _ _)))

end RWZ.ExteriorCollar
