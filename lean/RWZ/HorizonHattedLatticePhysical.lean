import RWZ.HorizonHattedLatticeBounds

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Composition helper: the coefficient estimate is the already proved
physical H8, not an assumed N1 state or matching estimate. Final physical
exports below discharge it for each parity. -/
theorem horizon_hatted_state_from_coefficient_bound (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (σ : ℂ) (hσ : ‖σ‖ = 1)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue d.w N-(-1:ℂ)^N*(σ/(2*π:ℂ))‖ ≤ K/sqrt (N:ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℝ,
      ‖horizonHattedLatticeValue d N X/Complex.exp (((N:ℂ)/2)*(X:ℂ))-σ‖ ≤ K/sqrt (N:ℝ) ∧
      ‖horizonHattedLatticeDerivative d N X/(((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*(X:ℂ)))-σ‖ ≤ K/sqrt (N:ℝ) := by
  obtain ⟨K,hK,hb⟩ := hb
  have hQ0 : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  refine ⟨4*π*K+8*potentialMass d.V,by positivity,?_⟩
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hNat.eventually_ge_atTop (8*potentialMass d.V)] with N hN hQN
  have hN0 : 0 < N := by omega
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hsp : 0 < sqrt (N:ℝ) := sqrt_pos.mpr (by exact_mod_cast hN0)
  have hsq : sqrt (N:ℝ) ≤ (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _,?_⟩
    have hh := mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ)) (sub_nonneg.mpr hNR)
    nlinarith
  have hpi : (2*(π:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  have hscale : 2*(π:ℂ)*(σ/(2*π:ℂ)) = σ := by field_simp
  have ha : ‖2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N-σ‖ ≤ 2*π*K/sqrt (N:ℝ) := by
    calc
      _ = 2*π*‖physicalSourceResidue d.w N-(-1:ℂ)^N*(σ/(2*π:ℂ))‖ := by
        have hh := horizon_hatted_multiplier_error d.w N (σ/(2*π:ℂ))
        rw [hscale] at hh
        exact hh
      _ ≤ 2*π*(K/sqrt (N:ℝ)) := mul_le_mul_of_nonneg_left (hb N hN) (by positivity)
      _ = _ := by ring
  have hQ : 4*potentialMass d.V ≤ (N:ℝ)/2 := by linarith
  have hcap : 2*(2*π*K/sqrt (N:ℝ))+8*potentialMass d.V/(N:ℝ) ≤
      (4*π*K+8*potentialMass d.V)/sqrt (N:ℝ) := by
    calc
      _ ≤ 2*(2*π*K/sqrt (N:ℝ))+8*potentialMass d.V/sqrt (N:ℝ) :=
        add_le_add_left (div_le_div_of_nonneg_left (by positivity) hsp hsq) _
      _ = _ := by ring
  intro X
  have hh := horizon_hatted_lattice_unit_error d hVi N hN0 hQ σ hσ
    (2*π*K/sqrt (N:ℝ)) (by positivity) ha X
  exact ⟨hh.1.trans hcap,hh.2.trans hcap⟩

/-- Actual RW hatted IN, including BOTH ordinary state rows at every high
lattice point and every finite real observer, with no matching premise. -/
theorem horizon_hatted_rw_high_lattice (L : ℝ) (hL : 6 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℝ,
      ‖horizonHattedLatticeValue (physicalRWExpansion L) N X/
        Complex.exp (((N:ℂ)/2)*(X:ℂ))-1‖ ≤ K/sqrt (N:ℝ) ∧
      ‖horizonHattedLatticeDerivative (physicalRWExpansion L) N X/
        (((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*(X:ℂ)))-1‖ ≤ K/sqrt (N:ℝ) :=
  horizon_hatted_state_from_coefficient_bound (physicalRWExpansion L) (physical_rw_integrable hL)
    1 (by norm_num) (physical_rw_source_h8 L)

/-- Zerilli's actual high-lattice hatted rows tend to MINUS one. The
physical parity sign is discharged by its actual principal coefficient. -/
theorem horizon_hatted_zerilli_high_lattice (lam : ℝ) (hlam : 2 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℝ,
      ‖horizonHattedLatticeValue (physicalZerilliExpansion lam hlam) N X/
        Complex.exp (((N:ℂ)/2)*(X:ℂ))+1‖ ≤ K/sqrt (N:ℝ) ∧
      ‖horizonHattedLatticeDerivative (physicalZerilliExpansion lam hlam) N X/
        (((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*(X:ℂ)))+1‖ ≤ K/sqrt (N:ℝ) := by
  simpa only [sub_neg_eq_add] using horizon_hatted_state_from_coefficient_bound
    (physicalZerilliExpansion lam hlam) (physical_zerilli_integrable hlam) (-1) (by norm_num)
    (physical_zerilli_source_h8 (show 0 < lam by linarith))

end RWZ
