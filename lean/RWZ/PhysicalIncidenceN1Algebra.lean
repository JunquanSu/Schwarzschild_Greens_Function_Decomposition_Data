import RWZ.PhysicalIncidenceSmallTransportControls
import RWZ.HorizonPeriodLeading
import RWZ.ExteriorCriticalReturn
import RWZ.NIADensityBanks

namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric GreenKernel
open scoped Topology

theorem det_bound (v w : RadialState) : ‖horizonStateDet v w‖ ≤ 2*‖v‖*‖w‖ := by
  unfold horizonStateDet
  calc
    _ ≤ ‖v.1‖*‖w.2‖+‖v.2‖*‖w.1‖ := by simpa only [norm_mul] using norm_sub_le (v.1*w.2) (v.2*w.1)
    _ ≤ ‖v‖*‖w‖+‖v‖*‖w‖ := add_le_add
      (mul_le_mul (norm_fst_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem det_difference (H U h u : RadialState) :
    horizonStateDet H U-horizonStateDet h u = horizonStateDet (H-h) U+horizonStateDet h (U-u) := by
  simp only [horizonStateDet,Prod.fst_sub,Prod.snd_sub]
  ring

theorem det_error {H U h u : RadialState} {ε CH CU MH MU : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hCH : 0 ≤ CH) (hCU : 0 ≤ CU) (hMH : 0 ≤ MH)
    (hH : ‖H-h‖ ≤ CH*ε) (hU : ‖U-u‖ ≤ CU*ε) (hh : ‖h‖ ≤ MH) (hu : ‖u‖ ≤ MU) :
    ‖horizonStateDet H U-horizonStateDet h u‖ ≤ 2*(CH*(MU+CU)+MH*CU)*ε := by
  have hUn : ‖U‖ ≤ MU+CU := by
    calc
      _ = ‖(U-u)+u‖ := by rw [sub_add_cancel]
      _ ≤ ‖U-u‖+‖u‖ := norm_add_le _ _
      _ ≤ CU*ε+MU := add_le_add hU hu
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hε1 hCU]
  have hMU : 0 ≤ MU+CU := (norm_nonneg U).trans hUn
  rw [det_difference]
  calc
    _ ≤ ‖horizonStateDet (H-h) U‖+‖horizonStateDet h (U-u)‖ := norm_add_le _ _
    _ ≤ 2*‖H-h‖*‖U‖+2*‖h‖*‖U-u‖ := add_le_add (det_bound _ _) (det_bound _ _)
    _ ≤ 2*(CH*ε)*(MU+CU)+2*MH*(CU*ε) := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) hUn (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hU (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Quantitative normalization by the ACTUAL companion scalar. No gap
is involved; closeness to1 bounds its inverse automatically. -/
theorem normalized_state_error {r : ℂ} {H h : RadialState} {ε C D M : ℝ}
    (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hsmall : ‖r-1‖ ≤ (1/2:ℝ)) (hr : ‖r-1‖ ≤ D*ε)
    (hH : ‖r • H-h‖ ≤ C*ε) (hh : ‖h‖ ≤ M) :
    ‖H-h‖ ≤ 2*(C+D*M)*ε := by
  have hn : (1/2:ℝ) ≤ ‖r‖ := by
    have he := norm_sub_norm_le (1:ℂ) r
    rw [norm_one,norm_sub_rev] at he
    linarith
  have hid : r • (H-h) = (r • H-h)-(r-1) • h := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  have hb : ‖r‖*‖H-h‖ ≤ (C+D*M)*ε := by
    rw [←_root_.norm_smul r (H-h),hid]
    calc
      _ ≤ ‖r • H-h‖+‖(r-1) • h‖ := norm_sub_le _ _
      _ = ‖r • H-h‖+‖r-1‖*‖h‖ := by rw [_root_.norm_smul (r-1) h]
      _ ≤ C*ε+(D*ε)*M := add_le_add hH (mul_le_mul hr hh (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hhalf := mul_le_mul_of_nonneg_right hn (norm_nonneg (H-h))
  linarith

theorem rate_control {R : ℝ} (hR : 1 ≤ R) :
    0 < Real.sqrt R ∧ 1 ≤ Real.sqrt R ∧ 1/R ≤ 1/Real.sqrt R ∧ 1/R^2 ≤ 1/Real.sqrt R := by
  have hp : 0 < R := by linarith
  have hsp : 0 < Real.sqrt R := Real.sqrt_pos.mpr hp
  have hs1 : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  have hsr : Real.sqrt R ≤ R := by nlinarith [Real.sq_sqrt hp.le]
  have hsq : Real.sqrt R ≤ R^2 := hsr.trans (by nlinarith)
  exact ⟨hsp,hs1,one_div_le_one_div_of_le hsp hsr,one_div_le_one_div_of_le hsp hsq⟩

end RWZ.PhysicalIncidenceN1

#print axioms RWZ.PhysicalIncidenceN1.normalized_state_error
