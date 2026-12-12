import RWZ.HorizonCriticalTransferRate
import RWZ.HorizonCriticalOuterLegsComposition

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Exactly the unevaluated inner factor in Beauvoir's ACTUAL period split. -/
theorem horizon_critical_transfer_outer_inner_dictionary (ell : ℕ) (R : ℝ) (s : ℂ) :
    horizonCriticalInnerOperator ell R s=
      horizonCriticalOuterLegFlow .axial ell (1/R) (Real.pi-1/sqrt R) s (2/sqrt R) := by
  have ht : horizonCriticalTransferEnd R-horizonCriticalTransferStart R=2/sqrt R := by
    unfold horizonCriticalTransferEnd horizonCriticalTransferStart; ring
  have hg : horizonCriticalTransferGenerator ell R s =
      horizonMonodromyGenerator (Complex.I*s)
        (horizonCriticalOuterLegWeight .axial ell (1/R) (Real.pi-1/sqrt R) s) := by
    funext u
    apply ContinuousLinearMap.ext
    intro v
    simp only [horizonCriticalTransferGenerator,horizon_monodromy_generator_apply,
      horizonCriticalOuterLegWeight,horizonCriticalTransferStart]
  change propagationSeries (horizonCriticalTransferGenerator ell R s)
      (horizonCriticalTransferEnd R-horizonCriticalTransferStart R)=_
  rw [ht,hg]
  rfl

/-- Actual state row order: J converts the left planes to (u,u_X/s).
The two columns have physical determinant -2, not +2. -/
theorem horizon_critical_transfer_physical_plane (z : ℂ) (v : RadialState) :
    horizonCriticalTransferJ (horizonCriticalTransferPlane z v)=
      (Complex.exp (-z)*v.1+Complex.exp z*v.2,
       Complex.exp (-z)*v.1-Complex.exp z*v.2) := by
  simp only [horizonCriticalTransferPlane,horizon_critical_transfer_matrix_apply,horizon_critical_transfer_J_apply]
  apply Prod.ext <;> dsimp only <;> ring

noncomputable def horizonCriticalTransferMu (s : ℂ) := Complex.exp (2*Real.pi*Complex.I*s)
noncomputable def horizonCriticalTransferHalfPhase (s : ℂ) := Complex.exp (Real.pi*Complex.I*s)

theorem horizon_critical_transfer_mu_ne_zero (s : ℂ) : horizonCriticalTransferMu s≠0 :=
  Complex.exp_ne_zero _

theorem horizon_critical_transfer_half_phase_square (s : ℂ) :
    (horizonCriticalTransferHalfPhase s)^2=horizonCriticalTransferMu s := by
  unfold horizonCriticalTransferHalfPhase horizonCriticalTransferMu
  rw [pow_two,←Complex.exp_add]
  congr 1
  ring

/-- Critical-to-unwrapped-wave coefficients: diag(eta^-1,eta),
eta=exp(pi*i*s). This identity follows from z=-s*(X-i*pi). -/
theorem horizon_critical_transfer_phase_restore (s X : ℂ) :
    Complex.exp (-(-s*(X-Complex.I*Real.pi)))=
      Complex.exp (s*X)*(horizonCriticalTransferHalfPhase s)⁻¹ ∧
    Complex.exp (-s*(X-Complex.I*Real.pi))=
      Complex.exp (-s*X)*horizonCriticalTransferHalfPhase s := by
  unfold horizonCriticalTransferHalfPhase
  constructor
  · rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    ring
  · rw [←Complex.exp_add]
    congr 1
    ring

/-- Pure leading algebra, NOT an actual whole-period estimate. The shear
is derived from the actual endpoint unit connection in Planes. -/
theorem horizon_critical_transfer_global_wave_shear (eta : ℂ) (heta : eta≠0) (v : RadialState) :
    let d := horizonCriticalTransferMatrix eta⁻¹ 0 0 eta
    let di := horizonCriticalTransferMatrix eta 0 0 eta⁻¹
    d (horizonCriticalTransferWaveMap (di v))=(v.1,2*Complex.I*eta^2*v.1+v.2) := by
  simp only [horizon_critical_transfer_matrix_apply,horizon_critical_transfer_wave_map,mul_zero,zero_mul,add_zero,zero_add]
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

/-- Restoring the positive +2pi*i period gives lower coefficient +2i.
Changing the contour direction or one J changes this test. -/
theorem horizon_critical_transfer_period_model (mu : ℂ) (hmu : mu≠0) (v : RadialState) :
    horizonCriticalTransferMatrix mu 0 0 mu⁻¹
      (v.1,2*Complex.I*mu*v.1+v.2)=(mu*v.1,2*Complex.I*v.1+mu⁻¹*v.2) := by
  rw [horizon_critical_transfer_matrix_apply]
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

/-- The two proposed coefficient vectors have the asserted determinant.
This is model algebra, not an actual H/UP selection theorem. -/
theorem horizon_critical_transfer_model_coefficient_determinant (mu : ℂ) :
    (1-mu⁻¹^2)*1-(2*Complex.I*mu⁻¹)*(2*Complex.I*mu⁻¹)=1+3*mu⁻¹^2 := by
  ring_nf
  simp
  ring

end RWZ
