import RWZ.HorizonCauchyPhysical
import RWZ.PhysicalFrobeniusAsymptotic

namespace RWZ
open Real Finset

/-- The two actual Taylor interfaces differ only in multiplication order. -/
theorem horizon_residue_taylor_normalization (W : ℂ → ℂ) (j : ℕ) :
    physicalTaylorCoeff W j = horizonTaylorCoefficient W j := by
  unfold physicalTaylorCoeff horizonTaylorCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The primitive physical RW estimate now has Pasteur's exact coefficient type. -/
theorem horizon_residue_rw_coefficient_input (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      ‖physicalRWCoeff L j-(3/4:ℂ)*(j:ℂ)‖ ≤ C*sqrt (j:ℝ) := by
  obtain ⟨C,hC,hb⟩ := physical_rw_taylor_coefficient_sqrt L
  refine ⟨C,hC,?_⟩
  intro j hj
  simpa only [physicalRWCoeff, horizon_residue_taylor_normalization] using hb j hj

/-- The actual polar coefficient error is unconditional for lambda>0. -/
theorem horizon_residue_zerilli_coefficient_input {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      ‖physicalZerilliCoeff lam j-(-1/4:ℂ)*(j:ℂ)‖ ≤ C*sqrt (j:ℝ) := by
  obtain ⟨C,hC,hb⟩ := physical_zerilli_taylor_coefficient_sqrt hlam
  refine ⟨C,hC,?_⟩
  intro j hj
  simpa only [physicalZerilliCoeff, horizon_residue_taylor_normalization] using hb j hj

theorem horizon_residue_stability_constant_nonneg (α : ℂ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ horizonStabilityConstant α C := by
  unfold horizonStabilityConstant
  positivity

/-- The already proved RW model error is no larger than another inverse root. -/
theorem horizon_residue_rw_model_tail {n : ℕ} (hn : 1 ≤ n) :
    1/(π*(2*(n:ℝ)+1)) ≤ 1/sqrt ((n:ℝ)+1) := by
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : sqrt ((n:ℝ)+1) ≤ (n:ℝ)+1 := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hp : (1:ℝ) ≤ π := by linarith [two_le_pi]
  have hd : sqrt ((n:ℝ)+1) ≤ π*(2*(n:ℝ)+1) := by
    calc
      _ ≤ (n:ℝ)+1 := hs
      _ ≤ 2*(n:ℝ)+1 := by linarith
      _ ≤ π*(2*(n:ℝ)+1) := le_mul_of_one_le_left (by positivity) hp
  exact one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) hd

theorem horizon_residue_zerilli_model_tail (n : ℕ) :
    1/(2*π*(2*((n+1:ℕ):ℝ)+1)) ≤ 1/sqrt ((n+1:ℕ):ℝ) := by
  have hnR : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by norm_num
  have hs : sqrt ((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hp : (1:ℝ) ≤ 2*π := by linarith [two_le_pi]
  have hd : sqrt ((n+1:ℕ):ℝ) ≤ 2*π*(2*((n+1:ℕ):ℝ)+1) := by
    calc
      _ ≤ ((n+1:ℕ):ℝ) := hs
      _ ≤ 2*((n+1:ℕ):ℝ)+1 := by nlinarith
      _ ≤ 2*π*(2*((n+1:ℕ):ℝ)+1) := le_mul_of_one_le_left (by positivity) hp
  exact one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) hd

/-- Actual unsigned RW finite Frobenius residues at every N>=2.
There is no coefficient estimate or recurrence premise in this theorem. -/
theorem horizon_physical_rw_residue_bound (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalFrobeniusResidue (physicalRWCoeff L) N-(1/(2*π):ℂ)‖ ≤ K/sqrt (N:ℝ) := by
  obtain ⟨C,hC,hb⟩ := horizon_residue_rw_coefficient_input L
  refine ⟨horizonStabilityConstant (3/4) C+1, by
    have h := horizon_residue_stability_constant_nonneg (3/4) hC
    linarith, ?_⟩
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hn : 1 ≤ n := by omega
  have h := physical_rw_residue_remainder L hn hC (fun j hj _hjN => hb j hj)
  have ht := horizon_residue_rw_model_tail hn
  calc
    _ ≤ _ := h
    _ ≤ horizonStabilityConstant (3/4) C/sqrt ((n+1:ℕ):ℝ)+1/sqrt ((n+1:ℕ):ℝ) := by
      exact add_le_add_left (by simpa only [Nat.cast_add,Nat.cast_one] using ht) _
    _ = _ := by rw [add_div]

/-- Actual polar finite Frobenius residues have the opposite limiting sign. -/
theorem horizon_physical_zerilli_residue_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalFrobeniusResidue (physicalZerilliCoeff lam) N+(1/(2*π):ℂ)‖ ≤ K/sqrt (N:ℝ) := by
  obtain ⟨C,hC,hb⟩ := horizon_residue_zerilli_coefficient_input hlam
  refine ⟨horizonStabilityConstant (-1/4) C+1, by
    have h := horizon_residue_stability_constant_nonneg (-1/4) hC
    linarith, ?_⟩
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have hn : 1 ≤ n := by omega
  have h := physical_zerilli_residue_remainder lam hn hC (fun j hj _hjN => hb j hj)
  calc
    _ ≤ _ := h
    _ ≤ horizonStabilityConstant (-1/4) C/sqrt ((n+1:ℕ):ℝ)+1/sqrt ((n+1:ℕ):ℝ) :=
      add_le_add_left (horizon_residue_zerilli_model_tail n) _
    _ = _ := by rw [add_div]

/-- c_N=(-1)^N R_N is the source q=exp X obstruction, as z=-q.
This theorem is about the actual constructed coefficient residue in s=-ik;
it does not assert a global boundary-normalized frequency-residue identity. -/
theorem horizon_physical_rw_signed_residue_bound (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalRWCoeff L) N-(-1:ℂ)^N/(2*π)‖ ≤ K/sqrt (N:ℝ) := by
  obtain ⟨K,hK,hb⟩ := horizon_physical_rw_residue_bound L
  refine ⟨K,hK,?_⟩
  intro N hN
  have he : (-1:ℂ)^N/(2*π) = (-1:ℂ)^N*(1/(2*π):ℂ) := by ring
  rw [he, physical_source_residue_error]
  exact hb N hN

theorem horizon_physical_zerilli_signed_residue_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalZerilliCoeff lam) N+(-1:ℂ)^N/(2*π)‖ ≤ K/sqrt (N:ℝ) := by
  obtain ⟨K,hK,hb⟩ := horizon_physical_zerilli_residue_bound hlam
  refine ⟨K,hK,?_⟩
  intro N hN
  have he : physicalSourceResidue (physicalZerilliCoeff lam) N+(-1:ℂ)^N/(2*π) =
      physicalSourceResidue (physicalZerilliCoeff lam) N-(-1:ℂ)^N*(-(1/(2*π):ℂ)) := by ring
  rw [he, physical_source_residue_error]
  simpa only [sub_neg_eq_add] using hb N hN

/-- Both physical parities, with constants chosen once for the fixed angular mode. -/
theorem horizon_physical_fixed_ell_signed_bounds (ell : ℕ) (hell : 2 ≤ ell) :
    let L : ℝ := (ell:ℝ)*((ell:ℝ)+1)
    let lam : ℝ := (L-2)/2
    ∃ KR KZ : ℝ, 0 ≤ KR ∧ 0 ≤ KZ ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalRWCoeff L) N-(-1:ℂ)^N/(2*π)‖ ≤ KR/sqrt (N:ℝ) ∧
      ‖physicalSourceResidue (physicalZerilliCoeff lam) N+(-1:ℂ)^N/(2*π)‖ ≤ KZ/sqrt (N:ℝ) := by
  dsimp only
  let L : ℝ := (ell:ℝ)*((ell:ℝ)+1)
  let lam : ℝ := (L-2)/2
  have he : (2:ℝ) ≤ (ell:ℝ) := by exact_mod_cast hell
  have hlam : 0 < lam := by
    dsimp [lam,L]
    nlinarith [sq_nonneg ((ell:ℝ)-2)]
  obtain ⟨KR,hKR,hRW⟩ := horizon_physical_rw_signed_residue_bound L
  obtain ⟨KZ,hKZ,hZ⟩ := horizon_physical_zerilli_signed_residue_bound hlam
  exact ⟨KR,KZ,hKR,hKZ,fun N hN => ⟨hRW N hN,hZ N hN⟩⟩

end RWZ
