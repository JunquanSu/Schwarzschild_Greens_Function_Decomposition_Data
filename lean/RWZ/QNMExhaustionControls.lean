import RWZ.QNMExhaustionBanks

namespace RWZ.QNMExhaustion
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros ExteriorJost
open scoped Topology ComplexConjugate

theorem actual_RW_high_spectrum_control :
    ∃ R0 : ℝ, ∃ N0 : ℕ, 1≤R0 ∧ ∀ s : ℂ,
      s.re≤0 → s.im<0 → R0≤‖s‖ →
      (PhysicalIncidence.Ainc .axial 2 (by decide) 1 s=0 ↔
        ∃ n : ℕ, N0≤n ∧ s=sPole 2 (by decide) n) :=
  actual_RW_high_zero_exhaustion 2 (by decide)

theorem actual_Z32_high_both_banks_control :
    ∃ R0 : ℝ, ∃ N0 : ℕ, 1≤R0 ∧ ∀ (σ : ℝ) (s : ℂ),
      (σ=1 ∨ σ= -1) → s.re≤0 → s∈rayDampingDomain σ → R0≤‖s‖ →
      (ContinuedUP.fullW .polar 32 (by decide) σ s=0 ↔ ∃ n : ℕ, N0≤n ∧
        ((σ=1 ∧ s=sPole 32 (by decide) n) ∨ (σ= -1 ∧ s=conj (sPole 32 (by decide) n)))) :=
  actual_RWZ_high_zero_exhaustion .polar 32 (by decide)

theorem model_origin_excluded : ¬‖PhysicalQNM.model 0‖≤(1/64:ℝ) := by
  norm_num [PhysicalQNM.model]

theorem model_centers_known (n : ℕ) : PhysicalQNM.model (PhysicalQNM.center n)=0 :=
  PhysicalQNM.model_center n

theorem derivative_wrong_sign_excluded (n : ℕ) :
    deriv PhysicalQNM.model (PhysicalQNM.center n)≠ -4*(Real.pi:ℂ)*Complex.I := by
  rw [PhysicalQNM.model_center_derivative]
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  linarith [Real.pi_pos]

theorem center_wrong_bank_excluded (n : ℕ) : ¬0≤(PhysicalQNM.center n).im := by
  have hp : 0<height := lt_trans (by norm_num) height_clearance
  simp [PhysicalQNM.center]
  exact hp

theorem winding_index_known (n : ℕ) :
    (((n:ℤ)+1:ℤ):ℂ)*2*(Real.pi:ℂ)*Complex.I =
      (Real.log 3:ℂ)+(Real.pi:ℂ)*Complex.I -
        4*(Real.pi:ℂ)*Complex.I*PhysicalQNM.center n := by
  push_cast
  linear_combination -(PhysicalQNM.center_phase n)

end RWZ.QNMExhaustion
