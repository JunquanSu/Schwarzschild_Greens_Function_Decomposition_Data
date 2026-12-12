import RWZ.SpecialFrequencyCOReal

namespace RWZ
open Filter Set MeasureTheory Polynomial
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def coWFactor (u v : ℂ) : ℂ := (3/524288)*
  (-8229856-7240812*u-2077308*u^2+6132704*v+5163504*u*v+1305759*u^2*v-
   4035552*v^2-3282804*u*v^2-730818*u^2*v^2+2266080*v^3+1795320*u*v^3+
   352485*u^2*v^3-1037280*v^4-805500*u*v^4-140040*u^2*v^4+
   361440*v^5+276480*u*v^5+42795*u^2*v^5-84960*v^6-64260*u*v^6-
   8910*u^2*v^6+10080*v^7+7560*u*v^7+945*u^2*v^7)

theorem co_w_polynomial (u v : ℂ) :
    (32+24*u+3*u^2-3*u^3)*coR u v+(4+3*u)*coS u v-32 =
      coWFactor u v*(u*v-v+u) := by
  norm_num [coWFactor,coR,coS,coP,coA,Polynomial.derivative_add,
    Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow]
  <;> ring

theorem co_w_rational (r : ℂ) (hr : r ≠ 0) (h1 : r-1 ≠ 0) :
    (32+24*r⁻¹+3*r⁻¹^2-3*r⁻¹^3)*coR r⁻¹ (r-1)⁻¹+
      (4+3*r⁻¹)*coS r⁻¹ (r-1)⁻¹ = 32 := by
  have hrel : r⁻¹*(r-1)⁻¹-(r-1)⁻¹+r⁻¹ = 0 := by field_simp; ring
  have h := co_w_polynomial r⁻¹ (r-1)⁻¹
  rw [hrel,mul_zero] at h
  exact sub_eq_zero.mp h

/-- Actual source-normalized W[xi,U]=32, derived from the rational state. -/
theorem co_xi_wronskian (X : ℝ) :
    (specialXi 6 X:ℂ)*coRealPrime X-((deriv (specialXi 6) X:ℝ):ℂ)*coRealU X = 32 := by
  rw [(special_xi_derivative (by norm_num : (6:ℝ) ≤ 6) X).deriv]
  have hn : (exteriorRho X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by have := exterior_rho_gt_one X; linarith)
  have h1 : (exteriorRho X:ℂ)-1 ≠ 0 := by exact_mod_cast (by have := exterior_rho_gt_one X; linarith : exteriorRho X-1 ≠ 0)
  have hp : (4:ℂ)+3*(exteriorRho X:ℂ)⁻¹ ≠ 0 := by
    have hz := (exterior_z_mem X).1
    have hh : (4:ℝ)+3*exteriorZ X ≠ 0 := by positivity
    exact_mod_cast hh
  let u : ℂ := (exteriorRho X:ℂ)⁻¹
  let v : ℂ := ((exteriorRho X:ℂ)-1)⁻¹
  let D : ℂ := physicalDarbouxU 6 X
  have hfactor : (4+3*u)*(4+D) = 32+24*u+3*u^2-3*u^3 := by
    dsimp [D,physicalDarbouxU,darbouxU,darbouxGamma,exteriorZ]
    push_cast
    norm_num only [Nat.cast_ofNat]
    change (4+3*u)*(4+(4+3*u^2*(1-u)/(4+3*u))) = _
    have hpu : 4+3*u ≠ 0 := hp
    have hd := div_mul_cancel₀ (3*u^2*(1-u)) hpu
    linear_combination hd
  have he : Complex.exp (-4*(X:ℂ))*Complex.exp (4*(X:ℂ)) = 1 := by
    rw [←Complex.exp_add]; norm_num
  have hxi : (specialXi 6 X:ℂ) = (4+3*u)*Complex.exp (-4*(X:ℂ)) := by
    dsimp [specialXi,darbouxGamma,exteriorZ,u]
    push_cast
    norm_num
  have hxip : ((-darbouxU 6 (exteriorZ X)*specialXi 6 X:ℝ):ℂ) = -D*(specialXi 6 X:ℂ) := by
    dsimp [D,physicalDarbouxU]
    push_cast
    rfl
  rw [hxip,hxi]
  change (4+3*u)*Complex.exp (-4*(X:ℂ)) * (Complex.exp (4*(X:ℂ))*(4*coR u v+coS u v)) -
    (-D*((4+3*u)*Complex.exp (-4*(X:ℂ))))*(Complex.exp (4*(X:ℂ))*coR u v) = 32
  calc
    _ = (Complex.exp (-4*(X:ℂ))*Complex.exp (4*(X:ℂ)))*
      ((4+3*u)*(4+D)*coR u v+(4+3*u)*coS u v) := by ring
    _ = 32 := by rw [he,hfactor,one_mul]; exact co_w_rational _ hn h1

theorem co_ratio_derivative (X : ℝ) :
    HasDerivAt (fun Y => coRealU Y/(specialXi 6 Y:ℂ)) (32*(chDensity 6 X:ℂ)) X := by
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  have hd := (co_real_derivative X).div ((special_xi_derivative (by norm_num) X).ofReal_comp) hn
  convert hd using 1
  have hw := co_xi_wronskian X
  rw [(special_xi_derivative (by norm_num) X).deriv] at hw
  dsimp [chDensity]
  push_cast
  push_cast at hw
  have hnum : coRealPrime X*(specialXi 6 X:ℂ)-coRealU X*
      (-((darbouxU 6 (exteriorZ X):ℝ):ℂ)*(specialXi 6 X:ℂ)) = 32 := by linear_combination hw
  rw [hnum]
  ring

noncomputable def coHorizonConstant : ℂ := -(135:ℂ)*(Real.exp 8:ℂ)/524288
noncomputable def coSelected : ℂ := -(16777216:ℂ)/(135*(Real.exp 8:ℂ))

 theorem co_real_exp_identity (X : ℝ) :
    Real.exp (4*X)^2 = Real.exp (8*exteriorRho X)*(exteriorRho X-1)^8 := by
  calc
    _ = Real.exp (8*X) := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ = _ := by
      conv_lhs => rw [←exterior_inverse X]
      rw [tortoise,mul_add,Real.exp_add]
      congr 1
      rw [show (8:ℝ) = (8:ℕ) by norm_num,Real.exp_nat_mul,
        Real.exp_log (by have := exterior_rho_gt_one X; linarith)]

 theorem co_ratio_formula (X : ℝ) :
    coRealU X/(specialXi 6 X:ℂ) =
      Complex.exp (8*(exteriorRho X:ℂ))*coNumerator.eval (exteriorRho X:ℂ)/
        (4*(exteriorRho X:ℂ)+3) := by
  let r : ℂ := exteriorRho X
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (by have := exterior_rho_gt_one X; linarith)
  have h1 : r-1 ≠ 0 := by
    dsimp [r]
    exact_mod_cast (by have := exterior_rho_gt_one X; linarith : exteriorRho X-1 ≠ 0)
  have hp : 4*r+3 ≠ 0 := by
    dsimp [r]
    exact_mod_cast (show 4*exteriorRho X+3 ≠ 0 by have := exterior_rho_gt_one X; linarith)
  have he : Complex.exp (4*(X:ℂ))^2 = Complex.exp (8*r)*(r-1)^8 := by
    have hh := congrArg (fun y : ℝ => (y:ℂ)) (co_real_exp_identity X)
    simpa only [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,r] using hh
  have hxi : (specialXi 6 X:ℂ) = (4+3/r)*(Complex.exp (4*(X:ℂ)))⁻¹ := by
    dsimp [specialXi,darbouxGamma,exteriorZ,r]
    push_cast
    norm_num
    rw [Complex.exp_neg]
    simp only [div_eq_mul_inv]
  have hR := co_numerator_identity r hr h1
  change Complex.exp (4*(X:ℂ))*coR r⁻¹ (r-1)⁻¹/(specialXi 6 X:ℂ) =
    Complex.exp (8*r)*coNumerator.eval r/(4*r+3)
  rw [hR,hxi]
  have hform : 4+3/r = (4*r+3)/r := by field_simp [hr] <;> ring
  rw [hform]
  have hquot : Complex.exp (4*(X:ℂ))*(coNumerator.eval r/(r*(r-1)^8))/
      ((4*r+3)/r*(Complex.exp (4*(X:ℂ)))⁻¹) =
      Complex.exp (4*(X:ℂ))^2*coNumerator.eval r/((r-1)^8*(4*r+3)) := by
    field_simp [hr,h1,hp,Complex.exp_ne_zero]
    <;> ring
  rw [hquot,he]
  field_simp [h1,hp]
  <;> ring

 theorem co_rho_horizon_limit : Tendsto exteriorRho atBot (𝓝 1) := by
  have ht := exterior_z_horizon_limit.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  simpa [exteriorZ] using ht

 theorem co_ratio_horizon_limit :
    Tendsto (fun X => coRealU X/(specialXi 6 X:ℂ)) atBot (𝓝 coHorizonConstant) := by
  have hr : Tendsto (fun X => (exteriorRho X:ℂ)) atBot (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp co_rho_horizon_limit
  have he := Complex.continuous_exp.tendsto (8*(1:ℂ)) |>.comp (hr.const_mul 8)
  have hn := coNumerator.continuous.tendsto 1 |>.comp hr
  have hd := (hr.const_mul 4).add_const 3
  have ht := (he.mul hn).div hd (by norm_num : (4*(1:ℂ)+3) ≠ 0)
  have ht' : Tendsto (fun X => Complex.exp (8*(exteriorRho X:ℂ))*
      coNumerator.eval (exteriorRho X:ℂ)/(4*(exteriorRho X:ℂ)+3)) atBot (𝓝 coHorizonConstant) := by
    convert ht using 1
    norm_num [coNumerator,coHorizonConstant,Complex.ofReal_exp]
    <;> ring
  simpa only [co_ratio_formula] using ht' 

/-- The elementary rational-exp primitive is identified with the ACTUAL
finite CH quadrature, using its integrability and the derived horizon limit. -/
theorem co_actual_quadrature (X : ℝ) :
    coRealU X = (specialXi 6 X:ℂ)*(coHorizonConstant+32*(chIntegral 6 X:ℂ)) := by
  have hi : IntegrableOn (fun Y => (32:ℂ)*(chDensity 6 Y:ℂ)) (Iic X) :=
    (ch_density_integrable (by norm_num : (6:ℝ) ≤ 6) X).ofReal.const_mul _
  have hf := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun Y (_ : Y ∈ Iic X) => co_ratio_derivative Y) hi co_ratio_horizon_limit
  have hcoe : (∫ Y in Iic X, (chDensity 6 Y:ℂ)) = (chIntegral 6 X:ℂ) := integral_complex_ofReal
  rw [integral_const_mul,hcoe] at hf
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  have hh := (div_eq_iff hn).mp (show coRealU X/(specialXi 6 X:ℂ) =
      coHorizonConstant+32*(chIntegral 6 X:ℂ) by linear_combination -hf)
  exact hh.trans (mul_comm _ _)

theorem co_selected_nonzero : coSelected ≠ 0 := by
  unfold coSelected
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 8)))

/-- Actual normalized UP selection, now with a DERIVED C_O. -/
theorem co_actual_selection (X : ℝ) :
    coRealU X = (32/coSelected)*(specialXi 6 X:ℂ)*(1+coSelected*(chIntegral 6 X:ℂ)) := by
  rw [co_actual_quadrature]
  dsimp [coSelected,coHorizonConstant]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 8)]
  <;> ring

theorem co_actual_bank_CO {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.value .axial 2 σ (-4) X =
      (32/coSelected)*(specialXi 6 X:ℂ)*(1+coSelected*(chIntegral 6 X:ℂ)) := by
  exact (congrArg Prod.fst (co_actual_global_state hσ X)).trans (co_actual_selection X)

end RWZ
#print axioms RWZ.co_actual_bank_CO
