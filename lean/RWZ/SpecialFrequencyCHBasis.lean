import RWZ.SpecialFrequencyCHIntegral

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1400000

noncomputable def chPositive (L : ℝ) : ℝ → ℂ :=
  physicalRWCanonicalHorizon L (darbouxGamma L:ℂ)

theorem ch_positive_derivative (L X : ℝ) :
    HasDerivAt (chPositive L) (deriv (chPositive L) X) X :=
  (continued_horizon_derivative (physical_rw_continuous L) _ _ _ X).differentiableAt.hasDerivAt

theorem ch_positive_equation (L X : ℝ) :
    HasDerivAt (deriv (chPositive L))
      (((darbouxGamma L:ℂ)^2+(physicalRW L X:ℂ))*chPositive L X) X :=
  canonical_horizon_ode (physicalRWExpansion L) _ X

theorem ch_positive_unit {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => chPositive L X/Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (chPositive L) X/
      ((darbouxGamma L:ℂ)*Complex.exp ((darbouxGamma L:ℂ)*(X:ℂ)))) atBot (𝓝 1) :=
  canonical_horizon_unit_state (physicalRWExpansion L) _ (by simpa using special_gamma_positive hL)

theorem ch_phi_normalized {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    chPhi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)) =
      ((L-2+3*exteriorZ X:ℝ):ℂ)/((L+1:ℝ):ℂ) := by
  unfold chPhi specialXi
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  have he : ((-darbouxGamma L*X:ℝ):ℂ) = -(darbouxGamma L:ℂ)*(X:ℂ) := by push_cast; ring
  rw [he]
  have hp : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast at hp ⊢
  field_simp [hp,Complex.exp_ne_zero]
  <;> ring

theorem ch_phi_unit {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => chPhi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (chPhi L) X/
      (-(darbouxGamma L:ℂ)*Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ)))) atBot (𝓝 1) := by
  have hp : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hr : Tendsto (fun X => L-2+3*exteriorZ X) atBot (𝓝 (L+1)) := by
    convert (exterior_z_horizon_limit.const_mul 3).const_add (L-2) using 1 <;> ring
  have h0 : Tendsto (fun X => chPhi L X/Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))) atBot (𝓝 1) := by
    have ht := ((Complex.continuous_ofReal.tendsto _).comp hr).div_const ((L+1:ℝ):ℂ)
    simp only [div_self hp] at ht
    apply ht.congr'
    filter_upwards [] with X
    exact (ch_phi_normalized hL X).symm
  refine ⟨h0,?_⟩
  have hg : (darbouxGamma L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_gamma_positive hL).ne'
  have ht := ((physical_darboux_complex_endpoint_limits hL).1.div_const (darbouxGamma L:ℂ)).mul h0
  simp only [div_self hg,one_mul] at ht
  apply ht.congr'
  filter_upwards [] with X
  rw [(ch_phi_derivative hL X).deriv]
  field_simp [hg,Complex.exp_ne_zero]
  <;> ring

theorem ch_positive_wronskian {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    wronskian (chPhi L X) (deriv (chPhi L) X)
      (chPositive L X) (deriv (chPositive L) X) = 2*(darbouxGamma L:ℂ) := by
  let W := fun Y => wronskian (chPhi L Y) (deriv (chPhi L) Y)
    (chPositive L Y) (deriv (chPositive L) Y)
  have hd (Y : ℝ) : HasDerivAt W 0 Y := by
    have hp := (ch_phi_derivative hL Y).differentiableAt.hasDerivAt
    convert (hp.mul (ch_positive_equation L Y)).sub
      ((ch_positive_derivative L Y).mul (ch_phi_equation hL Y)) using 1 <;> ring
  have hg : (darbouxGamma L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_gamma_positive hL).ne'
  have ht := (((ch_phi_unit hL).1.mul (ch_positive_unit hL).2).const_mul (darbouxGamma L:ℂ)).add
    (((ch_positive_unit hL).1.mul (ch_phi_unit hL).2).const_mul (darbouxGamma L:ℂ))
  have hl : Tendsto W atBot (𝓝 (2*(darbouxGamma L:ℂ))) := by
    simp only [one_mul,mul_one,←two_mul] at ht
    apply ht.congr'
    filter_upwards [] with Y
    unfold W wronskian
    rw [show -(darbouxGamma L:ℂ)*(Y:ℂ) = -((darbouxGamma L:ℂ)*(Y:ℂ)) by ring,
      Complex.exp_neg]
    field_simp [hg,Complex.exp_ne_zero]
    <;> ring
  have hc (Y : ℝ) : W Y = W X := is_const_of_deriv_eq_zero
    (fun Y => (hd Y).differentiableAt) (fun Y => (hd Y).deriv) Y X
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))) hl

theorem ch_positive_ratio_zero {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (fun X => chPositive L X/chPhi L X) atBot (𝓝 0) := by
  have hs : 0 < (darbouxGamma L:ℂ).re := by simpa using special_gamma_positive hL
  have hj : Tendsto (chPositive L) atBot (𝓝 0) :=
    complex_horizon_normalized_decay hs one_ne_zero (by simpa using (ch_positive_unit hL).1)
  have hi : Tendsto (specialInverseXi L) atBot (𝓝 0) :=
    complex_horizon_normalized_decay hs one_ne_zero (by simpa using (special_inverse_xi_unit_state hL).1)
  have ht := hj.mul hi
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [] with X
  have hx : (specialXi L X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive hL X).ne'
  have hp : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  dsimp [chPhi,specialInverseXi]
  field_simp [hx,hp]

theorem ch_positive_ratio_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (fun Y => chPositive L Y/chPhi L Y)
      (2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2*(chDensity L X:ℂ)) X := by
  have hp := (ch_phi_derivative hL X).differentiableAt.hasDerivAt
  have hh := (ch_positive_derivative L X).div hp (ch_phi_nonzero hL X)
  have hw := ch_positive_wronskian hL X
  unfold wronskian at hw
  have hinv : 1/(chPhi L X)^2 = ((L+1:ℝ):ℂ)^2*(chDensity L X:ℂ) := by
    have hx : (specialXi L X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive hL X).ne'
    have hph : ((L+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    dsimp [chPhi,chDensity]
    push_cast at hph ⊢
    field_simp [hx,hph]
    <;> ring
  convert hh using 1
  rw [mul_comm (deriv (chPositive L) X), hw]
  rw [div_eq_mul_one_div,hinv]
  ring

/-- The second solution is identified from the actual positive canonical
state and the finite quadrature, using improper FTC and a derived zero limit. -/
theorem ch_positive_reduction {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    chPositive L X = 2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2*chPsi L X := by
  have hi : IntegrableOn (fun Y => 2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2*(chDensity L Y:ℂ))
      (Iic X) := (ch_density_integrable hL X).ofReal.const_mul _
  have hf := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun Y (_ : Y ∈ Iic X) => ch_positive_ratio_derivative hL Y) hi (ch_positive_ratio_zero hL)
  have hcoe : (∫ Y in Iic X, (chDensity L Y:ℂ)) = (chIntegral L X:ℂ) := integral_complex_ofReal
  rw [integral_const_mul,hcoe,sub_zero] at hf
  change 2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2*(chIntegral L X:ℂ) = chPositive L X/chPhi L X at hf
  have he := (div_eq_iff (ch_phi_nonzero hL X)).mp hf.symm
  rw [chPsi]
  calc
    _ = (2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2*(chIntegral L X:ℂ))*chPhi L X := he
    _ = _ := by ring

theorem ch_psi_equation {L : ℝ} (hL : 6 ≤ L) (X : ℝ) :
    HasDerivAt (deriv (chPsi L))
      (((darbouxGamma L:ℂ)^2+(physicalRW L X:ℂ))*chPsi L X) X := by
  have hg : 2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2 ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (special_gamma_positive hL).ne'))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith)))
  have he : chPsi L = fun Y => chPositive L Y/(2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2) := by
    funext Y
    apply (eq_div_iff hg).mpr
    rw [ch_positive_reduction hL Y]
    ring
  rw [he]
  have hd : deriv (fun Y => chPositive L Y/(2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2)) =
      fun Y => deriv (chPositive L) Y/(2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2) := by
    funext Y
    exact deriv_div_const _
  rw [hd]
  convert (ch_positive_equation L X).div_const (2*(darbouxGamma L:ℂ)*((L+1:ℝ):ℂ)^2) using 1 <;> ring

end RWZ
