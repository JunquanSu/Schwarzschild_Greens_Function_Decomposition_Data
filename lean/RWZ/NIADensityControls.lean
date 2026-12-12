import RWZ.NIADensityLateral

namespace RWZ
open Real Complex Set Filter GreenKernel
open scoped Topology ComplexConjugate

/-- Independent rational conjugate frame with nu=1,q=2,H=(3,4).
It is synthetic algebraic truth, not an evaluated physical cut strength. -/
theorem nia_density_control_frame_W :
    wronskian (3:ℂ) 4 (2+Complex.I) (-Complex.I)= -8-7*Complex.I ∧
    wronskian (3:ℂ) 4 (2-Complex.I) Complex.I= -8+7*Complex.I ∧
    wronskian (2+Complex.I) (-Complex.I) (2-Complex.I) Complex.I=4*Complex.I := by
  constructor
  · unfold wronskian; ring
  · constructor <;> unfold wronskian <;> ring

theorem nia_density_control_frame_jump :
    (3*(2+Complex.I)/(-8-7*Complex.I)-3*(2-Complex.I)/(-8+7*Complex.I):ℂ)=36*Complex.I/113 := by
  norm_num [Complex.ext_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem nia_density_control_wrong_sign :
    (3*(2+Complex.I)/(-8-7*Complex.I)-3*(2-Complex.I)/(-8+7*Complex.I):ℂ) ≠ -36*Complex.I/113 := by
  rw [nia_density_control_frame_jump]
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem nia_density_control_missing_two :
    (3*(2+Complex.I)/(-8-7*Complex.I)-3*(2-Complex.I)/(-8+7*Complex.I):ℂ) ≠ 18*Complex.I/113 := by
  rw [nia_density_control_frame_jump]
  intro he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem nia_density_control_wrong_W_square :
    ((-8-7*Complex.I)*(-8+7*Complex.I):ℂ)=113 ∧ (-8-7*Complex.I)^2 ≠ (113:ℂ) := by
  constructor
  · rw [Complex.ext_iff]; norm_num
  · intro he; have hi := congrArg Complex.im he; norm_num [pow_two,Complex.mul_im,Complex.mul_re] at hi

theorem nia_density_control_q_null (nu hX hY W : ℂ) : 2*Complex.I*nu*0*hX*hY/W=0 := by ring

theorem nia_density_control_AS_not_generic (p : Parity) : ¬ NIARegular p 2 (by decide) 4 := by
  intro h
  have he := nia_density_regular_excludes_AS p 2 (by decide) h
  norm_num [multipoleL,darbouxGamma] at he

theorem nia_density_control_actual_H_reality (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (ν X : ℝ) :
    conj ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X)=
      (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X := by
  have he := (nia_density_horizon_real p ell hell (-ν) X).1
  rw [Complex.ofReal_neg] at he
  exact he

theorem nia_density_control_axis (ν : ℝ) :
    -Complex.I*(-Complex.I*(ν:ℂ))= -(ν:ℂ) ∧ Complex.I*(-(ν:ℂ))= -Complex.I*(ν:ℂ) := by
  constructor
  · ring_nf
    simp
  · ring

/-- Zero strengths/normalization factors do not settle a singular full
ratio: even the elementary quotient epsilon/epsilon has assigned0 but
punctured value1. This is not a statement about the physical AS kernel. -/
theorem nia_density_control_assigned_ratio :
    (0:ℂ)/(0:ℂ)=0 ∧ ∀ z : ℂ, z ≠ 0 → z/z=1 := by
  exact ⟨by simp,fun z hz => div_self hz⟩

end RWZ
