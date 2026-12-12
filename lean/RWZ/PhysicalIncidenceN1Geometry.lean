import RWZ.PhysicalIncidenceN1Algebra

namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

noncomputable def mu (s : ℂ) : ℂ := horizonFloquetMultiplier s
noncomputable def anchor (R : ℝ) : ℂ := -(1/(R:ℂ))
noncomputable def phase (R : ℝ) (s : ℂ) : ℂ := Complex.exp (s*anchor R)
noncomputable def muBound (a : ℝ) : ℝ := Real.exp (2*Real.pi*a)
noncomputable def hModel (s : ℂ) : RadialState := (1-(mu s)⁻¹^2,2*Complex.I/mu s)
noncomputable def uModel (s : ℂ) : RadialState := (2*Complex.I/mu s,1)
noncomputable def hBound (a : ℝ) : ℝ := 1+(muBound a)^2+2*muBound a
noncomputable def uBound (a : ℝ) : ℝ := 1+2*muBound a

theorem mu_nonzero (s : ℂ) : mu s ≠ 0 := PhysicalIncidenceProjector.multiplier_nonzero s

theorem anchor_cast (R : ℝ) : anchor R = ((-(1/R):ℝ):ℂ) := by simp [anchor]

theorem mu_norm_bounds {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖mu s‖ ≤ muBound a ∧ ‖(mu s)⁻¹‖ ≤ muBound a := by
  have hi : |s.im| ≤ a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hp : (2*(Real.pi:ℂ)*Complex.I*s).re = -2*Real.pi*s.im := by simp [Complex.mul_re]
  have hm : (-(2*(Real.pi:ℂ)*Complex.I*s)).re = 2*Real.pi*s.im := by rw [Complex.neg_re,hp]; ring
  constructor
  · rw [mu,horizonFloquetMultiplier,Complex.norm_exp,hp]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hi).1,Real.pi_pos])
  · rw [mu,horizonFloquetMultiplier,←Complex.exp_neg,Complex.norm_exp,hm]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hi).2,Real.pi_pos])

theorem model_bounds {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖hModel s‖ ≤ hBound a ∧ ‖uModel s‖ ≤ uBound a := by
  have hm := (mu_norm_bounds hs).2
  have hM : 0 ≤ muBound a := (Real.exp_pos _).le
  have hfirst : ‖1-(mu s)⁻¹^2‖ ≤ 1+(muBound a)^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_pow]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) _
  have hsecond : ‖2*Complex.I/mu s‖ ≤ 2*muBound a := by
    rw [div_eq_mul_inv,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  constructor
  · change max ‖1-(mu s)⁻¹^2‖ ‖2*Complex.I/mu s‖ ≤ _
    exact max_le (hfirst.trans (by dsimp [hBound]; linarith))
      (hsecond.trans (by dsimp [hBound]; nlinarith))
  · change max ‖2*Complex.I/mu s‖ ‖(1:ℂ)‖ ≤ _
    rw [norm_one]
    exact max_le (hsecond.trans (by dsimp [uBound]; linarith))
      (by dsimp [uBound]; linarith)

theorem real_cutoff (ell : ℕ) {a R : ℝ} (ha : 0 < a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R) : 2*(a+1) ≤ R := by
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR (mem_closedBall_self ha.le)
  linarith [hd.2.1]

theorem phase_bounds {a R : ℝ} {s : ℂ} (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) : ‖phase R s‖ ≤ Real.exp 2 ∧ ‖(phase R s)⁻¹‖ ≤ Real.exp 2 := by
  have h := horizon_period_leading_anchor_phase ha hR hs
  constructor
  · exact h.1
  · simpa only [phase,anchor,←Complex.exp_neg,neg_mul] using h.2

noncomputable def test (R : ℝ) (s : ℂ) : RadialState := horizonPeriodLeadingInverse s (anchor R) (1,0)

theorem test_apply (R : ℝ) (s : ℂ) : test R s = ((phase R s)⁻¹/2,phase R s/2) := by
  rw [test,horizon_period_leading_inverse_apply]
  simp [phase,←Complex.exp_neg,neg_mul]

theorem test_bound {a R : ℝ} {s : ℂ} (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) : ‖test R s‖ ≤ Real.exp 2/2 := by
  rw [test_apply]
  change max ‖(phase R s)⁻¹/2‖ ‖phase R s/2‖ ≤ _
  rw [norm_div,norm_div]
  norm_num only [Complex.norm_ofNat]
  exact max_le (div_le_div_of_nonneg_right (phase_bounds ha hR hs).2 (by norm_num))
    (div_le_div_of_nonneg_right (phase_bounds ha hR hs).1 (by norm_num))

noncomputable def modelScale (R : ℝ) (s : ℂ) : ℂ := 2*phase R s/mu s

theorem model_scale_bound {a R : ℝ} {s : ℂ} (ha : 0 ≤ a) (hR : 2*(a+1) ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) : ‖modelScale R s‖ ≤ 2*Real.exp 2*muBound a := by
  rw [modelScale,div_eq_mul_inv,norm_mul,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (phase_bounds ha hR hs).1 (by norm_num))
    (mu_norm_bounds hs).2 (norm_nonneg _) (by positivity)

theorem model_determinant (s : ℂ) : horizonStateDet (hModel s) (uModel s) = 1+3*(mu s)⁻¹^2 :=
  PhysicalIncidenceProjector.Controls.plan_two_shears (mu_nonzero s)

end RWZ.PhysicalIncidenceN1
