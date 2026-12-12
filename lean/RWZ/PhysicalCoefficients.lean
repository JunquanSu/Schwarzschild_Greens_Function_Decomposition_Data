import RWZ.LambertGlobalBound
import RWZ.PhysicalHorizon
import RWZ.HorizonCauchyPhysical
import RWZ.PhysicalFrobeniusAsymptotic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

/-- The actual physical potential on the constructed z=-exp(X) sheet. -/
noncomputable def physicalHorizonW (p : Parity) (ell : ℕ) (z : ℂ) : ℂ :=
  match p with
  | .axial => physicalComplexRW (multipoleL ell) z
  | .polar => physicalComplexZerilli ((multipoleL ell-2)/2) z

noncomputable def physicalHorizonQPotential (p : Parity) (ell : ℕ) (q : ℂ) : ℂ :=
  physicalHorizonW p ell (-q)

noncomputable def physicalHorizonPrincipal : Parity → ℂ
  | .axial => 3/4
  | .polar => -1/4

noncomputable def physicalHorizonRemainder (p : Parity) (ell : ℕ) (z : ℂ) : ℂ :=
  physicalHorizonW p ell z-physicalHorizonPrincipal p*z/(1-z)^2

theorem physical_horizon_w_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : X < 0) :
    physicalHorizonW p ell (-(Real.exp X:ℂ)) = (physicalPotential p ell X:ℂ) := by
  have hL := multipole_L_bound ell hell
  cases p with
  | axial => exact physical_complex_rw_source (multipoleL ell) X hX
  | polar => exact physical_complex_zerilli_source ((multipoleL ell-2)/2) X (by linarith) hX

theorem physical_horizon_q_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : X < 0) :
    physicalHorizonQPotential p ell (Real.exp X:ℂ) = (physicalPotential p ell X:ℂ) :=
  physical_horizon_w_source p ell hell X hX

theorem physical_horizon_w_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (physicalHorizonW p ell) (Metric.ball (0:ℂ) 1) := by
  have hL := multipole_L_bound ell hell
  cases p with
  | axial => exact physical_complex_rw_analytic _
  | polar => exact physical_complex_zerilli_analytic (by linarith)

theorem physical_horizon_remainder_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (physicalHorizonRemainder p ell) (Metric.ball (0:ℂ) 1) := by
  have hL := multipole_L_bound ell hell
  cases p with
  | axial => exact physical_rw_remainder_analytic _
  | polar => exact physical_zerilli_remainder_analytic (by linarith)

theorem physical_horizon_global_weighted_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖z‖ < 1 →
      ‖1-z‖*Real.sqrt ‖1-z‖*‖physicalHorizonRemainder p ell z‖ ≤ M := by
  have hL := multipole_L_bound ell hell
  cases p with
  | axial => exact physical_rw_global_weighted_bound _
  | polar => exact physical_zerilli_global_weighted_bound (by linarith)

/-- Actual Taylor coefficients with the derivative/factorial normalization
used by the Cauchy consumer. No coefficient growth bound is assumed. -/
noncomputable def physicalHorizonWCoefficient (p : Parity) (ell n : ℕ) : ℂ :=
  iteratedDeriv n (physicalHorizonW p ell) 0/(n.factorial:ℂ)

noncomputable def physicalHorizonVCoefficient (p : Parity) (ell n : ℕ) : ℂ :=
  iteratedDeriv n (physicalHorizonQPotential p ell) 0/(n.factorial:ℂ)

/-- Exact z=-q coefficient dictionary, including its alternating sign. -/
theorem physical_horizon_coefficient_sign (p : Parity) (ell n : ℕ) :
    physicalHorizonVCoefficient p ell n = (-1:ℂ)^n*physicalHorizonWCoefficient p ell n := by
  unfold physicalHorizonVCoefficient physicalHorizonWCoefficient physicalHorizonQPotential
  rw [iteratedDeriv_comp_neg]
  simp only [neg_zero,smul_eq_mul,mul_div_assoc]

theorem physical_horizon_w_zero (p : Parity) (ell : ℕ) : physicalHorizonW p ell 0 = 0 := by
  cases p <;> simp [physicalHorizonW,physicalComplexRW,physicalComplexZerilli,
    complexRWPotential,complexZerilliPotential,physicalComplexRho,physical_lambert_zero]

theorem physical_horizon_coefficient_zero (p : Parity) (ell : ℕ) :
    physicalHorizonWCoefficient p ell 0 = 0 := by
  simp [physicalHorizonWCoefficient,physical_horizon_w_zero]

/-- The Cauchy and Frobenius workers use the same actual Taylor data. -/
theorem physical_taylor_normalizations (f : ℂ → ℂ) (n : ℕ) :
    physicalTaylorCoeff f n = horizonTaylorCoefficient f n := by
  simp [physicalTaylorCoeff,horizonTaylorCoefficient,div_eq_mul_inv,mul_comm]

/-- Independent low-order physical control from differentiating the actual
inverse and rational potential, without using any asymptotic estimate. -/
theorem physical_rw_first_taylor_coefficient (L : ℝ) :
    physicalRWCoeff L 1 = (3-(L:ℂ))/Complex.exp 1 := by
  have ht := physical_lambert_derivative 0 (by simp)
  simp only [physical_lambert_zero,sub_zero,mul_one] at ht
  have hr : HasDerivAt physicalComplexRho (-(Complex.exp 1)⁻¹) 0 := by
    simpa only [zero_sub] using (hasDerivAt_const (0:ℂ) (1:ℂ)).sub ht
  have hρ : physicalComplexRho 0 = 1 := by
    simp [physicalComplexRho,physical_lambert_zero]
  have hd := ((hr.sub_const 1).mul ((hr.const_mul (L:ℂ)).sub_const 3)).div
    (hr.pow 4) (by rw [hρ]; norm_num)
  have he : HasDerivAt (physicalComplexRW L) ((3-(L:ℂ))/Complex.exp 1) 0 := by
    convert hd using 1
    rw [hρ]
    simp only [sub_self,zero_mul,mul_zero,one_pow,sub_zero,div_one]
    ring
  simpa [physicalRWCoeff,physicalTaylorCoeff,iteratedDeriv_one] using he.deriv

/-- Actual RW obstruction estimate with the primitive coefficient bound
discharged by the physical Lambert/Laurent/Cauchy chain. -/
theorem physical_rw_residue_remainder_unconditional (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖physicalFrobeniusResidue (physicalRWCoeff L) (n+1)-(1/(2*π):ℂ)‖ ≤
        horizonStabilityConstant (3/4) C/sqrt ((n+1:ℕ):ℝ)+1/(π*(2*(n:ℝ)+1)) := by
  obtain ⟨C,hC,hb⟩ := physical_rw_taylor_coefficient_sqrt L
  refine ⟨C,hC,fun n hn => physical_rw_residue_remainder L hn hC ?_⟩
  intro j hj _
  simpa only [physicalRWCoeff,physical_taylor_normalizations] using hb j hj

/-- Actual polar obstruction estimate; lambda positivity is the physical
analytic-sheet condition, not an assumed asymptotic estimate. -/
theorem physical_zerilli_residue_remainder_unconditional {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖physicalFrobeniusResidue (physicalZerilliCoeff lam) (n+1)+(1/(2*π):ℂ)‖ ≤
        horizonStabilityConstant (-1/4) C/sqrt ((n+1:ℕ):ℝ)+
          1/(2*π*(2*((n+1:ℕ):ℝ)+1)) := by
  obtain ⟨C,hC,hb⟩ := physical_zerilli_taylor_coefficient_sqrt hlam
  refine ⟨C,hC,fun n hn => physical_zerilli_residue_remainder lam hn hC ?_⟩
  intro j hj _
  simpa only [physicalZerilliCoeff,physical_taylor_normalizations] using hb j hj

private theorem model_error_le_sqrt (n : ℕ) :
    1/(π*(2*(n:ℝ)+1)) ≤ (1/π)/sqrt ((n+1:ℕ):ℝ) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hN : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hs : sqrt ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ)+1 := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt hN.le]
    push_cast
    nlinarith [sq_nonneg (n:ℝ)]
  apply (div_le_div_iff₀ (by positivity : 0 < π*(2*(n:ℝ)+1))
    (sqrt_pos.mpr hN)).mpr
  have he : (1/π)*(π*(2*(n:ℝ)+1)) = 2*(n:ℝ)+1 := by field_simp
  rw [one_mul,he]
  exact hs

/-- All integer N>=2, with the actual source alternating sign. This is a
local physical Frobenius residue theorem, pending global Jost identification. -/
theorem physical_rw_source_h8 (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalRWCoeff L) N-(-1:ℂ)^N*(1/(2*π):ℂ)‖ ≤
        K/sqrt (N:ℝ) := by
  obtain ⟨C,hC,hb⟩ := physical_rw_residue_remainder_unconditional L
  refine ⟨horizonStabilityConstant (3/4) C+1/π,?_,?_⟩
  · unfold horizonStabilityConstant
    positivity
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : 1 ≤ n := by omega
  rw [physical_source_residue_error]
  calc
    _ ≤ _ := hb n hn
    _ ≤ horizonStabilityConstant (3/4) C/sqrt ((n+1:ℕ):ℝ)+
        (1/π)/sqrt ((n+1:ℕ):ℝ) := add_le_add_left (model_error_le_sqrt n) _
    _ = _ := by rw [add_div]

/-- Polar source residue has the opposite leading coefficient. -/
theorem physical_zerilli_source_h8 {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖physicalSourceResidue (physicalZerilliCoeff lam) N-(-1:ℂ)^N*(-1/(2*π):ℂ)‖ ≤
        K/sqrt (N:ℝ) := by
  obtain ⟨C,hC,hb⟩ := physical_zerilli_residue_remainder_unconditional hlam
  refine ⟨horizonStabilityConstant (-1/4) C+1/π,?_,?_⟩
  · unfold horizonStabilityConstant
    positivity
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : 1 ≤ n := by omega
  rw [physical_source_residue_error]
  simp only [neg_div,sub_neg_eq_add]
  have hm : 1/(2*π*(2*((n+1:ℕ):ℝ)+1)) ≤ 1/(π*(2*(n:ℝ)+1)) := by
    apply one_div_le_one_div_of_le (by positivity : 0 < π*(2*(n:ℝ)+1))
    push_cast
    nlinarith [pi_pos]
  calc
    _ ≤ _ := hb n hn
    _ ≤ horizonStabilityConstant (-1/4) C/sqrt ((n+1:ℕ):ℝ)+
        (1/π)/sqrt ((n+1:ℕ):ℝ) := add_le_add_left (hm.trans (model_error_le_sqrt n)) _
    _ = _ := by rw [add_div]; simp only [neg_div,Nat.succ_eq_add_one]
end RWZ
