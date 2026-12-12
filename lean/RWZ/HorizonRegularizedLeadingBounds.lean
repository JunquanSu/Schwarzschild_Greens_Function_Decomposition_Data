import RWZ.HorizonRegularizedLeadingInverse

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def horizonRegularizedLeadingPhaseBound (a : ℝ) : ℝ := Real.exp (2*Real.pi*a)
noncomputable def horizonRegularizedLeadingTarget (s : ℂ) : RadialState :=
  (1-(horizonPeriodLeadingMu s)⁻¹^2,2*Complex.I*(horizonPeriodLeadingMu s)⁻¹)
noncomputable def horizonRegularizedLeadingTargetBound (a : ℝ) : ℝ :=
  1+(horizonRegularizedLeadingPhaseBound a)^2+2*horizonRegularizedLeadingPhaseBound a
noncomputable def horizonRegularizedLeadingPrefactor (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) : ℂ :=
  -2/(horizonPeriodLeadingMu s*horizonRegularizedLeadingV2 ell hell R s)

theorem horizon_regularized_leading_phase_bound {s : ℂ} {a : ℝ} (hs : |s.im|≤a) :
    ‖(horizonPeriodLeadingMu s)⁻¹‖≤horizonRegularizedLeadingPhaseBound a := by
  unfold horizonPeriodLeadingMu horizonRegularizedLeadingPhaseBound
  rw [←Complex.exp_neg,Complex.norm_exp]
  have he : (-(2*(Real.pi:ℂ)*Complex.I*s)).re=2*Real.pi*s.im := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [he]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self s.im).trans hs) (by positivity))

theorem horizon_regularized_leading_target_bound {s : ℂ} {a : ℝ} (hs : |s.im|≤a) :
    ‖horizonRegularizedLeadingTarget s‖≤horizonRegularizedLeadingTargetBound a := by
  have hp := horizon_regularized_leading_phase_bound hs
  have hF : 0≤horizonRegularizedLeadingPhaseBound a := (Real.exp_pos _).le
  have h1 : ‖1-(horizonPeriodLeadingMu s)⁻¹^2‖≤1+(horizonRegularizedLeadingPhaseBound a)^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_pow]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) 1
  have h2 : ‖2*Complex.I*(horizonPeriodLeadingMu s)⁻¹‖≤2*horizonRegularizedLeadingPhaseBound a := by
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  change max _ _≤_
  apply max_le
  · exact h1.trans (by unfold horizonRegularizedLeadingTargetBound; nlinarith only [hF])
  · exact h2.trans (by unfold horizonRegularizedLeadingTargetBound; nlinarith only [sq_nonneg (horizonRegularizedLeadingPhaseBound a)])

theorem horizon_regularized_leading_E_inverse_dictionary (s : ℂ) (R : ℝ) :
    (horizonRegularizedLeadingE s R)⁻¹=Complex.exp (s*(-(1/(R:ℂ)))) := by
  unfold horizonRegularizedLeadingE
  rw [←Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem horizon_regularized_leading_prefactor_bound
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈closedBall (-(R:ℂ)) a) :
    ‖horizonRegularizedLeadingPrefactor ell hell R s‖≤
      4*horizonRegularizedLeadingPhaseBound a*Real.exp 2 := by
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hs
  have hRo : horizonCriticalOuterLegCutoff a≤R := by
    unfold horizonCriticalOuterLegCutoff
    linarith [hd.2.1]
  have hn : ‖s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have him := (horizon_critical_outer_leg_disk ha.le hRo hn).2.2.2
  have hμ := horizon_regularized_leading_phase_bound him
  have hE : ‖(horizonRegularizedLeadingE s R)⁻¹‖≤Real.exp 2 := by
    rw [horizon_regularized_leading_E_inverse_dictionary]
    exact (horizon_period_leading_anchor_phase ha.le hRo hn).1
  have hV : ‖(horizonRegularizedLeadingV2 ell hell R s)⁻¹‖≤2*Real.exp 2 :=
    (horizon_regularized_leading_actual_inverse ell hell ha hR hs).2.1.trans
      (mul_le_mul_of_nonneg_left hE (by norm_num))
  have he : horizonRegularizedLeadingPrefactor ell hell R s=
      (-2:ℂ)*(horizonRegularizedLeadingV2 ell hell R s)⁻¹*(horizonPeriodLeadingMu s)⁻¹ := by
    simp only [horizonRegularizedLeadingPrefactor,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat]
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_left hV (by norm_num)) hμ (norm_nonneg _)
    (by positivity : 0≤2*(2*Real.exp 2))).trans_eq (by ring)

end RWZ
