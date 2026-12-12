import RWZ.QNMResidueAllPositionsRate

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Explicit parity phase of the model CENTER. The positive real
exp(log 3/2) is sqrt 3; no root-frequency phase is silently reset. -/
theorem center_mu_phase (n : ℕ) :
    PhysicalIncidenceN1.mu (PhysicalQNM.center n)=
      (-Complex.I)*(-1:ℂ)^n*Complex.exp ((Real.log 3:ℂ)/2) := by
  have he : 2*(Real.pi:ℂ)*Complex.I*PhysicalQNM.center n=
      (Real.log 3:ℂ)/2+(-((Real.pi:ℂ)/2*Complex.I))+(n:ℂ)*(-((Real.pi:ℂ)*Complex.I)) := by
    linear_combination -(1/2:ℂ)*PhysicalQNM.center_phase n
  unfold PhysicalIncidenceN1.mu horizonFloquetMultiplier
  rw [he,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I,Complex.exp_neg,Complex.exp_pi_mul_I]
  simp only [Complex.inv_I,inv_neg,inv_one]
  ring

theorem leading_negative_phase (n : ℕ) {X Y : ℝ} (hX : X<0) (hY : Y<0) :
    leading n X Y=1/(3*(Real.pi:ℂ)*
      ((-Complex.I)*(-1:ℂ)^n*Complex.exp ((Real.log 3:ℂ)/2))*(realCenter n:ℂ)) := by
  rw [leading_negative n hX hY,center_mu_phase]

end RWZ.QNMResidueAllPositions
