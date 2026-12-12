import RWZ.GeneralASOutgoing

namespace RWZ
open Polynomial

theorem as_outgoing_control_ell2_factor : asHorizonFactor 4 8= -(135/16777216:ℝ) := by
  rw [as_horizon_factor_explicit (by norm_num) 8 (by omega) (by decide)]
  norm_num [Nat.factorial]

theorem as_outgoing_control_ell2_omega : asOmega 6 8 1= -135*Real.exp 8/16777216 := by
  rw [as_omega_one_factor (by norm_num) 8 (by omega) (by norm_num)]
  norm_num only [Nat.cast_ofNat,show (6:ℝ)-2=4 by norm_num,as_outgoing_control_ell2_factor]
  ring

theorem as_outgoing_control_ell2_co : asOutgoingCO 2= -16777216/(135*Real.exp 8) := by
  have hf : asOutgoingCO 2=1/asOmega 6 8 1 := by
    norm_num [asOutgoingCO,multipoleL,removableASIndex,Nat.choose]
  rw [hf,as_outgoing_control_ell2_omega]
  field_simp
  <;> ring

theorem as_outgoing_control_ell2_normalization : (8:ℝ)*(6-2)=32 := by norm_num
theorem as_outgoing_control_ell3_normalization : (40:ℝ)*(12-2)=400 := by norm_num

theorem as_outgoing_control_unit (b : ℝ) (hb : 0<b) (N : ℕ) (hN : 2≤N) :
    asOutgoingR b N 0 0=1 ∧ asOutgoingS b N 0 0=0 :=
  ⟨as_outgoing_r_zero hb N hN,as_outgoing_s_zero b N⟩

theorem as_outgoing_control_wrong_unit : (2:ℂ)*asOutgoingR 4 8 0 0≠1 := by
  rw [as_outgoing_r_zero (by norm_num) 8 (by omega)]
  norm_num

theorem as_outgoing_control_wrong_factor_sign : asHorizonFactor 4 8≠135/16777216 := by
  rw [as_outgoing_control_ell2_factor]
  norm_num

theorem as_outgoing_control_wrong_co_sign : asOutgoingCO 2≠16777216/(135*Real.exp 8) := by
  have hn := as_outgoing_co_negative 2 (by omega)
  have hp : 0<(16777216:ℝ)/(135*Real.exp 8) := by positivity
  linarith

theorem as_outgoing_control_ell3_bank (X : ℝ) :
    ContinuedUP.state .axial 3 (-1) (-20) X=(asOutgoingReal 3 X,deriv (asOutgoingReal 3) X) := by
  have h := as_outgoing_actual_global_state 3 (by omega) (Or.inr rfl) X
  norm_num [darbouxGamma,multipoleL] at h
  exact h

theorem as_outgoing_control_all_even (ell : ℕ) : Even (removableASIndex ell) := as_actual_index_even ell

theorem as_outgoing_control_free_W : (1:ℂ)*0-1*2= -2 := by norm_num

theorem as_outgoing_control_closed_guard : ¬(0≤(-1:ℂ).re) := by norm_num

end RWZ
