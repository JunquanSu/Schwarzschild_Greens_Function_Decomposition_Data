import RWZ.SpecialFrequencyCOQuadrature
import RWZ.ContinuedUPFrequency

/-! Ell2 physical infinity selection and real finite-bank consumers.
No general-ell claim, polar Green pole, or finite-part classification here. -/
namespace RWZ
open Filter Set ExteriorJost
open scoped Topology
set_option maxHeartbeats 1000000

theorem co_actual_CO_ell_two {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.value .axial 2 σ (-4) X =
      (32/(-(16777216:ℂ)/(135*(Real.exp 8:ℂ))))*(specialXi 6 X:ℂ)*
      (1+(-(16777216:ℂ)/(135*(Real.exp 8:ℂ)))*(chIntegral 6 X:ℂ)) :=
  co_actual_bank_CO hσ X

/-- Actual nonvacuous upper/lower lateral sequence, in BOTH rows. -/
theorem co_actual_lateral_state {h σ : ℝ} (hh : 0 < h) (hσ : σ=1 ∨ σ=-1) (t : ℝ) :
    Tendsto (fun n => (outgoingJost .axial 2 h σ (strictApproach σ (-4) n) t,
      outgoingPrime .axial 2 h σ (strictApproach σ (-4) n) t)) atTop
      (𝓝 (coU (exteriorRayPoint h 0 σ t),coUPrime (exteriorRayPoint h 0 σ t))) := by
  rw [co_actual_vertical_state hh hσ t]
  exact actual_state_approach_limit .axial 2 (by norm_num) hh hσ
    (by norm_num) (by rw [(co_as_damping hσ).1]) t

theorem co_actual_banks_equal (X : ℝ) :
    ContinuedUP.state .axial 2 1 (-4) X = ContinuedUP.state .axial 2 (-1) (-4) X := by
  rw [co_actual_global_state (Or.inl rfl),co_actual_global_state (Or.inr rfl)]

/-- Explicit finite rational-exp expression for the ACTUAL quadrature.
Every input coefficient of coNumerator is printed in COReal. -/
theorem co_explicit_actual_primitive (X : ℝ) :
    (chIntegral 6 X:ℂ) =
      (Complex.exp (8*(exteriorRho X:ℂ))*coNumerator.eval (exteriorRho X:ℂ)/
        (4*(exteriorRho X:ℂ)+3)-coHorizonConstant)/32 := by
  have hq := co_actual_quadrature X
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  have hh : coRealU X/(specialXi 6 X:ℂ) = coHorizonConstant+32*(chIntegral 6 X:ℂ) := by
    rw [hq]
    field_simp
  rw [co_ratio_formula] at hh
  linear_combination -hh/32

theorem co_finite_horizon_basis : chFiniteField 6 8 =
    fun X => chPhi 6 X+chSelected 6 8*chPsi 6 X := by
  funext X
  rw [ch_actual_selection (by norm_num : (6:ℝ) ≤ 6) 8 (by norm_num)
    (by norm_num [darbouxGamma])]
  dsimp [chPsi]
  ring

theorem co_outgoing_basis : coRealU =
    fun X => 7*coHorizonConstant*chPhi 6 X+224*chPsi 6 X := by
  funext X
  rw [co_actual_quadrature]
  dsimp [chPhi,chPsi]
  norm_num
  ring

theorem co_finite_denominator (X : ℝ) :
    wronskian (chFiniteField 6 8 X) (deriv (chFiniteField 6 8) X)
      (coRealU X) (coRealPrime X) = (700009:ℂ)/917504 := by
  have hph := (ch_phi_derivative (by norm_num : (6:ℝ) ≤ 6) X).differentiableAt.hasDerivAt
  have hps := (ch_psi_derivative (by norm_num : (6:ℝ) ≤ 6) X).differentiableAt.hasDerivAt
  have hF : deriv (chFiniteField 6 8) X = deriv (chPhi 6) X+chSelected 6 8*deriv (chPsi 6) X := by
    rw [co_finite_horizon_basis]
    exact (hph.add (hps.const_mul _)).deriv
  have hU : coRealPrime X = 7*coHorizonConstant*deriv (chPhi 6) X+224*deriv (chPsi 6) X := by
    rw [←(co_real_derivative X).deriv,co_outgoing_basis]
    exact ((hph.const_mul _).add (hps.const_mul _)).deriv
  have hw := ch_basis_wronskian (by norm_num : (6:ℝ) ≤ 6) X
  have halg : wronskian (chFiniteField 6 8 X) (deriv (chFiniteField 6 8) X)
      (coRealU X) (coRealPrime X) = (224-7*coHorizonConstant*chSelected 6 8)/49 := by
    rw [hF,hU,co_finite_horizon_basis,co_outgoing_basis]
    norm_num at hw
    unfold wronskian at hw ⊢
    linear_combination (224-7*coHorizonConstant*chSelected 6 8)*hw
  rw [halg,ch_exact_actual_ch]
  dsimp [coHorizonConstant]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 8)]
  <;> ring

/-- The actual continued UP bank and actual selected finite horizon germ
have a nonzero finite AS denominator; this is not a polar-pole assertion. -/
theorem co_actual_finite_bank_W {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    wronskian (chFiniteField 6 8 X) (deriv (chFiniteField 6 8) X)
      (ContinuedUP.value .axial 2 σ (-4) X) (ContinuedUP.first .axial 2 σ (-4) X) =
      (700009:ℂ)/917504 := by
  have he := co_actual_global_state hσ X
  rw [show ContinuedUP.value .axial 2 σ (-4) X = coRealU X from congrArg Prod.fst he,
    show ContinuedUP.first .axial 2 σ (-4) X = coRealPrime X from congrArg Prod.snd he]
  exact co_finite_denominator X

/-- Actual global bank limit, even at negative real spatial points: the
finite-state propagation is consumed from ContinuedUP, not redefined. -/
theorem co_actual_global_lateral_state {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun n => ContinuedUP.state .axial 2 σ (strictApproach σ (-4) n) X) atTop
      (𝓝 (coRealU X,coRealPrime X)) := by
  rw [←co_actual_global_state hσ X]
  exact ContinuedUP.state_strictApproach_limit .axial 2 (by norm_num) hσ
    (by norm_num) (by rw [(co_as_damping hσ).1]) X

theorem co_connections_distinct : coSelected-chSelected 6 8 ≠ 0 := by
  have hval : coSelected-chSelected 6 8 = -(2800036:ℂ)/(135*(Real.exp 8:ℂ)) := by
    rw [ch_exact_actual_ch]
    dsimp [coSelected]
    ring
  rw [hval]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))

/-- Actual finite RW AS quotient for a left source/order point X and right
point Y. The horizon row is the selected removable germ, never the raw
assigned resonant point. No polar pole/finite-part or general-ell conclusion. -/
theorem co_actual_finite_RW_quotient {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    (chFiniteField 6 8 X*ContinuedUP.value .axial 2 σ (-4) Y)/
      wronskian (chFiniteField 6 8 X) (deriv (chFiniteField 6 8) X)
        (ContinuedUP.value .axial 2 σ (-4) X) (ContinuedUP.first .axial 2 σ (-4) X) =
    (specialXi 6 X:ℂ)*(specialXi 6 Y:ℂ)*
      (1+chSelected 6 8*(chIntegral 6 X:ℂ))*(1+coSelected*(chIntegral 6 Y:ℂ))/
      (coSelected-chSelected 6 8) := by
  have hscale : ((700009:ℂ)/917504)*(7*coSelected) =
      32*(coSelected-chSelected 6 8) := by
    rw [ch_exact_actual_ch]
    dsimp [coSelected]
    ring
  have hs : (700009:ℂ)/917504 = 32*(coSelected-chSelected 6 8)/(7*coSelected) := by
    exact (eq_div_iff (mul_ne_zero (by norm_num) co_selected_nonzero)).mpr hscale
  rw [co_actual_finite_bank_W hσ X,hs,co_actual_bank_CO hσ Y,
    ch_actual_selection (by norm_num : (6:ℝ) ≤ 6) 8 (by norm_num) (by norm_num [darbouxGamma])]
  dsimp only [chPhi]
  norm_num only [show ((6:ℝ)+1:ℂ) = 7 by norm_num]
  have hc := co_selected_nonzero
  have hcd := co_connections_distinct
  generalize coSelected = c at *
  generalize chSelected 6 8 = d at *
  field_simp [hc,hcd]
  <;> ring

end RWZ
#print axioms RWZ.co_actual_CO_ell_two
#print axioms RWZ.co_actual_lateral_state
#print axioms RWZ.co_actual_finite_bank_W
