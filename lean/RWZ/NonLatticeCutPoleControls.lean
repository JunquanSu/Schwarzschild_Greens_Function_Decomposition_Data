import RWZ.NonLatticeCutPole
namespace RWZ.NonLatticeCutPole
open Complex FrequencyContourMeromorphic

theorem actual_quarter_both_bank_source (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ContinuedUP.fullW p 2 (by decide) σ (frequency (1/4))≠0 :=
  actual_fullW_nonzero p 2 (by decide) (by norm_num) quarter_is_nonlattice hσ

theorem actual_quarter_green_control (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    AnalyticAt ℂ (fun s=>germGreen p 2 (by decide) σ s X Y) (frequency (1/4)) :=
  actual_green_germ_analytic p 2 (by decide) (by norm_num) quarter_is_nonlattice hσ X Y

theorem actual_quarter_source_phase : sourceMultiplier (1/4)= -I := by
  rw [actual_source_multiplier]
  unfold cPlus
  rw [show -(2*(Real.pi:ℂ)*I)*((1/4:ℝ):ℂ)= -((Real.pi:ℂ)/2)*I by push_cast;ring,
    show -((Real.pi:ℂ)/2)*I= -((Real.pi:ℂ)/2*I) by ring,Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I]
  exact Complex.inv_I

theorem wrong_source_phase_rejected : sourceMultiplier (1/4)≠I := by
  rw [actual_quarter_source_phase]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem actual_generic_origin_log_control :
    miracleJet (OriginRadialLog.regularizer 6 (1/4)) 4= -255/256 := by
  rw [OriginRadialLog.actual_log_coefficient]
  norm_num

theorem wrong_origin_log_rejected : miracleJet (OriginRadialLog.regularizer 6 (1/4)) 4≠255/256 := by
  rw [actual_generic_origin_log_control]
  norm_num

theorem actual_negative_potential_control : complexRWPotential 6 (-1)=18 := by
  norm_num [complexRWPotential]

theorem wrong_negative_potential_sign_rejected : complexRWPotential 6 (-1)≠ -18 := by
  rw [actual_negative_potential_control]
  norm_num

theorem generic_bank_phase_norm_control : ‖Bank.bankFactor (1/2) 1‖=1 := Bank.bank_factor_norm _ _

theorem wrong_bank_phase_norm_rejected : ‖Bank.bankFactor (1/2) 1‖≠2 := by
  rw [generic_bank_phase_norm_control]
  norm_num

theorem quarter_source_not_pole (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ¬IsCutPole p 2 (by decide) σ (1/4) :=
  actual_not_IsCutPole p 2 (by decide) (by norm_num) quarter_is_nonlattice hσ
end RWZ.NonLatticeCutPole
