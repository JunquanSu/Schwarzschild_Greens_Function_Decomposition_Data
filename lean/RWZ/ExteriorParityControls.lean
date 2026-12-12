import RWZ.ExteriorParityStrength
import RWZ.CutStrengthRealityControls

namespace RWZ
open Complex ExteriorJost
open scoped Topology

theorem exterior_parity_ell2_gamma : darbouxGamma (multipoleL 2) = 4 := by
  norm_num [darbouxGamma,multipoleL]

theorem exterior_parity_ell2_strength_at_one :
    niaStrengthReal .polar 2 1 = (3/5:ℝ)*niaStrengthReal .axial 2 1 := by
  simpa only [exterior_parity_ell2_gamma,show (4-1)/(4+1:ℝ)=3/5 by norm_num] using
    exterior_parity_nia_strength 2 (by decide) (by norm_num : (0:ℝ)<1)

theorem exterior_parity_actual_Z2_AS_strength_zero : niaStrengthReal .polar 2 4 = 0 := by
  simpa only [exterior_parity_ell2_gamma] using exterior_parity_nia_AS_zero 2 (by decide)

/-- Actual gamma-s factor is retained at the AS point; this concludes only
annihilation of D applied to RW, never a 0/0 assignment for the polar UP. -/
theorem exterior_parity_actual_RW2_AS_annihilation {X : ℝ} (hX : 0 < X) :
    RightJost.first .axial 2 1 4 X+physicalDarbouxU (multipoleL 2) X*RightJost.value .axial 2 1 4 X = 0 := by
  have h := (exterior_parity_closed_state 2 (by decide) (σ:=1) (s:=4) (Or.inl rfl) hX
    (by norm_num : (4:ℂ) ≠ 0) (by norm_num [damping,speed])).1
  rw [exterior_parity_ell2_gamma] at h
  norm_num at h
  exact h.symm

theorem exterior_parity_AS_guard :
    (((4:ℂ)-4)/((4:ℂ)-4) ≠ 1) ∧ ((4+4:ℝ) ≠ 0) := by norm_num

theorem exterior_parity_wrong_ratio_rejected : (4-1)/(4+1:ℝ) ≠ (4+1)/(4-1) := by norm_num

theorem exterior_parity_W_factor_control :
    wronskian ((-2-3*Complex.I)+2*(1+Complex.I))
      ((2^2-4^2+(1:ℂ)^2)*(1+Complex.I)+2*(-2-3*Complex.I))
      ((-2+3*Complex.I)+2*(1-Complex.I))
      ((2^2-4^2+(1:ℂ)^2)*(1-Complex.I)+2*(-2+3*Complex.I)) = 30*Complex.I := by
  norm_num [wronskian]
  <;> ring

end RWZ
