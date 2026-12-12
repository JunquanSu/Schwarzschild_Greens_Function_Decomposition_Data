import RWZ.SpecialFrequencyStrengthDerivativeBanks

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

/-- The positive-frequency physical decaying state is xi/4. Its factor
is obtained from the actual ordered basis W=8 and Darboux annihilation,
not from an unproved growing-real-infinity uniqueness claim. -/
theorem strength_derivative_positive_AS {X : ℝ} (hX : 0<X) :
    RightJost.value .axial 2 1 4 X = (specialXi 6 X:ℂ)/4 ∧
    RightJost.first .axial 2 1 4 X = ((deriv (specialXi 6) X:ℝ):ℂ)/4 := by
  have hp := exterior_parity_closed_state 2 (by norm_num) (Or.inl rfl) hX
    (by norm_num : (4:ℂ) ≠ 0)
    (by norm_num [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] :
      0 ≤ (ExteriorJost.damping (4:ℂ) 1).re)
  norm_num [multipoleL,darbouxGamma] at hp
  have he := (ContinuedUP.state_eq_spatial .axial 2 (by norm_num) (Or.inr rfl)
    (by norm_num : (-4:ℂ) ≠ 0)
    (by norm_num [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] :
      0 ≤ (ExteriorJost.damping (-4:ℂ) (-1)).re) hX).symm.trans (co_actual_global_state (Or.inr rfl) X)
  have hw := RightJost.basisW_eq .axial 2 (by norm_num) (Or.inr rfl)
    (by norm_num : (-4:ℂ) ≠ 0)
    (by norm_num [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] :
      0 ≤ (ExteriorJost.damping (-4:ℂ) (-1)).re) hX
  norm_num only [RightJost.basisW,neg_neg,neg_neg,neg_mul,one_mul] at hw
  have he0 := congrArg Prod.fst he
  have he1 := congrArg Prod.snd he
  dsimp only [Prod.fst,Prod.snd] at he0 he1
  rw [he0,he1] at hw
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (special_xi_positive (by norm_num) X).ne'
  have hc := full_kernel_DU X
  have hv : RightJost.value .axial 2 1 4 X = (specialXi 6 X:ℂ)/4 := by
    apply (eq_div_iff (by norm_num : (4:ℂ)≠0)).mpr
    have hh : RightJost.value .axial 2 1 4 X*(32/(specialXi 6 X:ℂ))=8 := by
      rw [←hc]
      dsimp [wronskian] at hw
      linear_combination hw-coRealU X*hp.1
    field_simp [hn] at hh
    linear_combination hh/8
  refine ⟨hv,?_⟩
  rw [(special_xi_derivative (by norm_num : (6:ℝ) ≤ 6) X).deriv]
  push_cast
  rw [hv] at hp
  dsimp [physicalDarbouxU] at hp ⊢
  linear_combination -hp.1

theorem strength_derivative_bank_xi {X : ℝ} (hX : 0<X) :
    strengthDerivativeJet 1 X-strengthDerivativeJet (-1) X =
      (-Complex.I*(strengthDerivativeActual:ℂ)/4) •
        ((specialXi 6 X:ℂ),((deriv (specialXi 6) X:ℝ):ℂ)) := by
  have hb := strength_derivative_bank_difference hX
  rw [(strength_derivative_positive_AS hX).1] at hb
  rw [(strength_derivative_positive_AS hX).2] at hb
  apply Prod.ext
  · change (strengthDerivativeJet 1 X).1-(strengthDerivativeJet (-1) X).1 =
      (-Complex.I*(strengthDerivativeActual:ℂ)/4)*(specialXi 6 X:ℂ)
    linear_combination hb.1
  · change (strengthDerivativeJet 1 X).2-(strengthDerivativeJet (-1) X).2 =
      (-Complex.I*(strengthDerivativeActual:ℂ)/4)*((deriv (specialXi 6) X:ℝ):ℂ)
    linear_combination hb.2

end RWZ
