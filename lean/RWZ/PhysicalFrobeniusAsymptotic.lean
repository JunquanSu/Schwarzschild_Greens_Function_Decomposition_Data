import RWZ.PhysicalFrobeniusSource

namespace RWZ
open Real Finset

/-- Composed physical finite obstruction estimate. The sole analytic estimate
still required here is on the actual potential Taylor coefficients, not on
the recurrence, the residue or the desired conclusion. -/
theorem physical_rw_residue_remainder (L : ℝ) {n : ℕ} {C : ℝ}
    (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hδ : ∀ j, 1 ≤ j → j ≤ n+1 →
      ‖physicalRWCoeff L j-(3/4:ℂ)*(j:ℂ)‖ ≤ C*sqrt (j:ℝ)) :
    ‖physicalFrobeniusResidue (physicalRWCoeff L) (n+1)-(1/(2*π):ℂ)‖ ≤
      horizonStabilityConstant (3/4) C/sqrt ((n+1:ℕ):ℝ)+1/(π*(2*(n:ℝ)+1)) := by
  have h := horizon_rw_coefficient_remainder (b := physicalFrobeniusCoeff (physicalRWCoeff L) (-((n+1:ℕ):ℂ)/2))
    hn hC hδ
  have he : ∀ j : ℕ, (3/4:ℂ)*(j:ℂ)+(physicalRWCoeff L j-(3/4:ℂ)*(j:ℂ)) = physicalRWCoeff L j := by
    intro j
    ring
  simp only [he] at h
  exact h (fun m hm hmN => physical_frobenius_resonant_prefix _ (n+1) m hm hmN)

theorem physical_zerilli_residue_remainder (lam : ℝ) {n : ℕ} {C : ℝ}
    (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hδ : ∀ j, 1 ≤ j → j ≤ n+1 →
      ‖physicalZerilliCoeff lam j-(-1/4:ℂ)*(j:ℂ)‖ ≤ C*sqrt (j:ℝ)) :
    ‖physicalFrobeniusResidue (physicalZerilliCoeff lam) (n+1)+(1/(2*π):ℂ)‖ ≤
      horizonStabilityConstant (-1/4) C/sqrt ((n+1:ℕ):ℝ)+1/(2*π*(2*((n+1:ℕ):ℝ)+1)) := by
  have h := horizon_z_coefficient_remainder (b := physicalFrobeniusCoeff (physicalZerilliCoeff lam) (-((n+1:ℕ):ℂ)/2))
    hn hC hδ
  have he : ∀ j : ℕ, (-1/4:ℂ)*(j:ℂ)+(physicalZerilliCoeff lam j-(-1/4:ℂ)*(j:ℂ)) = physicalZerilliCoeff lam j := by
    intro j
    ring
  simp only [he] at h
  exact h (fun m hm hmN => physical_frobenius_resonant_prefix _ (n+1) m hm hmN)

theorem physical_source_residue_error (w : ℕ → ℂ) (N : ℕ) (A : ℂ) :
    ‖physicalSourceResidue w N-(-1)^N*A‖ = ‖physicalFrobeniusResidue w N-A‖ := by
  rw [physicalSourceResidue,←mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

end RWZ
