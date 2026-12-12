import RWZ.NonLatticeCutPoleLeftUnits
import RWZ.NegativeRadialBank

namespace RWZ.NonLatticeCutPole.Bank
open Set Filter Complex
open NegativeRadialBank
open scoped Topology

noncomputable def bankFactor (β : ℝ) (σ : ℝ) : ℂ :=
  Complex.exp (((β:ℂ)/2)*((σ*Real.pi:ℝ):ℂ)*Complex.I)

theorem bank_factor_nonzero (β : ℝ) (σ : ℝ) : bankFactor β σ≠0 := Complex.exp_ne_zero _

theorem bank_factor_norm (β : ℝ) (σ : ℝ) : ‖bankFactor β σ‖=1 := by
  rw [bankFactor,Complex.norm_exp]
  have hh : (((β:ℂ)/2)*((σ*Real.pi:ℝ):ℂ)*Complex.I).re=0 := by
    simp [Complex.mul_re,Complex.div_re]
  rw [hh,Real.exp_zero]

theorem actual_ray_exponential_phase (β : ℝ) {A σ t : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0<t) :
    Complex.exp (((β:ℂ)/2)*exteriorRayPoint A 0 σ t)=
      Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase (rayRho A σ t))*bankFactor β σ := by
  rw [actual_ray_phase hA hσ ht,mul_add,Complex.exp_add]
  congr 1
  unfold bankFactor
  congr 1
  ring

theorem actual_normalization_dictionary (β : ℝ) {A σ t : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0<t) (v : ℂ) :
    bankFactor β σ*v/Complex.exp (((β:ℂ)/2)*exteriorRayPoint A 0 σ t)=
      v/Complex.exp (((β:ℂ)/2)*NegativeRadialJost.phase (rayRho A σ t)) := by
  rw [actual_ray_exponential_phase β hA hσ ht]
  field_simp [bank_factor_nonzero β σ]
  ring

end RWZ.NonLatticeCutPole.Bank
