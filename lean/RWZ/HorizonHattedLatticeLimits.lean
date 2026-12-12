import RWZ.HorizonHattedLatticePhysical

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

private theorem hatted_nat_sqrt_atTop : Tendsto (fun N : ℕ => sqrt (N:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop).eventually_ge_atTop
    ((max B 0)^2)] with N hn
  calc
    B ≤ max B 0 := le_max_left _ _
    _ = sqrt ((max B 0)^2) := (sqrt_sq (le_max_right _ _)).symm
    _ ≤ sqrt (N:ℝ) := sqrt_le_sqrt hn

private theorem hatted_limit_from_error {F : ℕ → ℂ} (σ : ℂ) (K : ℝ)
    (hb : ∀ᶠ N : ℕ in atTop, ‖F N-σ‖ ≤ K/sqrt (N:ℝ)) : Tendsto F atTop (𝓝 σ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact _root_.squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) hb
    (hatted_nat_sqrt_atTop.const_div_atTop K)

theorem horizon_hatted_rw_lattice_limits (L : ℝ) (hL : 6 ≤ L) (X : ℝ) :
    Tendsto (fun N : ℕ => horizonHattedLatticeValue (physicalRWExpansion L) N X/
      Complex.exp (((N:ℂ)/2)*(X:ℂ))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => horizonHattedLatticeDerivative (physicalRWExpansion L) N X/
      (((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*(X:ℂ)))) atTop (𝓝 1) := by
  obtain ⟨K,_,hb⟩ := horizon_hatted_rw_high_lattice L hL
  exact ⟨hatted_limit_from_error 1 K (hb.mono fun N hn => (hn X).1),
    hatted_limit_from_error 1 K (hb.mono fun N hn => (hn X).2)⟩

theorem horizon_hatted_zerilli_lattice_limits (lam : ℝ) (hlam : 2 ≤ lam) (X : ℝ) :
    Tendsto (fun N : ℕ => horizonHattedLatticeValue (physicalZerilliExpansion lam hlam) N X/
      Complex.exp (((N:ℂ)/2)*(X:ℂ))) atTop (𝓝 (-1)) ∧
    Tendsto (fun N : ℕ => horizonHattedLatticeDerivative (physicalZerilliExpansion lam hlam) N X/
      (((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*(X:ℂ)))) atTop (𝓝 (-1)) := by
  obtain ⟨K,_,hb⟩ := horizon_hatted_zerilli_high_lattice lam hlam
  constructor
  · apply hatted_limit_from_error (-1) K
    simpa only [sub_neg_eq_add] using hb.mono (fun N hn => (hn X).1)
  · apply hatted_limit_from_error (-1) K
    simpa only [sub_neg_eq_add] using hb.mono (fun N hn => (hn X).2)

theorem horizon_hatted_literal_pole_product (d : PhysicalHorizonExpansion) (N : ℕ) (X : ℝ) :
    horizonHattedFactor ((N:ℂ)/2)*canonicalHorizon d (-((N:ℂ)/2)) X = 0 := by
  rw [horizon_hatted_factor_lattice,zero_mul]

end RWZ
