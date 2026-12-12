import RWZ.NegativeRadialJostAction

namespace RWZ.NonLatticeCutPole.Far
open Set Complex Filter Metric NegativeRadialJost
open scoped Topology

/-- Genuine real rate beta=2nu. Unlike the frozen integer construction,
this kernel uses the exact analytic radial phase, not an integer power. -/
noncomputable def damping (β : ℝ) (r : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((β:ℂ)*(phase (r-(t:ℂ))-phase r))
noncomputable def kernel (β : ℝ) (r : ℂ) (t : ℝ) : ℂ :=
  (1-damping β r t)/(β:ℂ)

theorem shifted_phase_real_nonpositive {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    (phase (r-(t:ℂ))-phase r).re≤0 := by
  have hs : (r-(t:ℂ)).re<0 := by simp only [sub_re,ofReal_re];linarith
  have hn : 0<‖1-r+(t:ℂ)‖ := by
    have h := one_sub_norm_lower (A:=0) (r:=r-(t:ℂ)) (by simpa only [neg_zero] using hs)
    rw [show 1-(r-(t:ℂ))=1-r+(t:ℂ) by ring] at h
    linarith
  have hd : 0<‖1-r‖ := by
    have h := one_sub_norm_lower (A:=0) (r:=r) (by simpa only [neg_zero] using hr)
    linarith
  have hrat : 0<‖(1-r+(t:ℂ))/(1-r)‖ := by rw [norm_div];positivity
  have hb : ‖(1-r+(t:ℂ))/(1-r)‖≤Real.exp t :=
    (ratio_bound hr ht).trans (by simpa [add_comm] using Real.add_one_le_exp t)
  have hl : Real.log ‖(1-r+(t:ℂ))/(1-r)‖≤t :=
    (Real.log_le_iff_le_exp hrat).mpr hb
  have he : (phase (r-(t:ℂ))-phase r).re= -t+Real.log ‖(1-r+(t:ℂ))/(1-r)‖ := by
    rw [norm_div,Real.log_div (ne_of_gt hn) (ne_of_gt hd)]
    simp only [phase,sub_re,add_re,Complex.log_re,ofReal_re]
    rw [show 1-(r-(t:ℂ))=1-r+(t:ℂ) by ring]
    ring
  rw [he]
  linarith

theorem damping_bound {β : ℝ} (hβ : 0≤β) {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    ‖damping β r t‖≤1 := by
  rw [damping,Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    mul_nonpos_of_nonneg_of_nonpos hβ (shifted_phase_real_nonpositive hr ht)

theorem kernel_bound {β : ℝ} (hβ : 0<β) {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    ‖kernel β r t‖≤2/β := by
  rw [kernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
  apply div_le_div_of_nonneg_right _ hβ.le
  exact (norm_sub_le (1:ℂ) _).trans (by simp only [norm_one];linarith [damping_bound hβ.le hr ht])

theorem damping_phase_ratio (β : ℝ) (r : ℂ) (t : ℝ) :
    damping β r t=Complex.exp ((β:ℂ)*phase (r-(t:ℂ)))/Complex.exp ((β:ℂ)*phase r) := by
  rw [damping,show (β:ℂ)*(phase (r-(t:ℂ))-phase r)=
    (β:ℂ)*phase (r-(t:ℂ))-(β:ℂ)*phase r by ring,Complex.exp_sub]

theorem damping_analytic (β t : ℝ) (ht : 0≤t) {r : ℂ} (hr : r.re<0) :
    AnalyticAt ℂ (fun r=>damping β r t) r := by
  have hs : (r-(t:ℂ)).re<0 := by simp only [sub_re,ofReal_re];linarith
  exact (analyticAt_const.mul (((phase_analytic hs).comp (f:=fun r : ℂ=>r-(t:ℂ))
    (analyticAt_id.sub analyticAt_const)).sub (phase_analytic hr))).cexp

theorem kernel_analytic (β t : ℝ) (ht : 0≤t) {r : ℂ} (hr : r.re<0) :
    AnalyticAt ℂ (fun r=>kernel β r t) r := by
  simpa only [kernel,div_eq_mul_inv] using
    (analyticAt_const.sub (damping_analytic β t ht hr)).mul
      (show AnalyticAt ℂ (fun _ : ℂ=>(β:ℂ)⁻¹) r from analyticAt_const)

/-- Continuity only on the actual integration half-line is used. A false
global log-branch continuity premise is not imported from integer powers. -/
theorem damping_continuousOn (β : ℝ) {r : ℂ} (hr : r.re<0) :
    ContinuousOn (damping β r) (Ici (0:ℝ)) := by
  intro t ht
  change 0≤t at ht
  have hs : (r-(t:ℂ)).re<0 := by simp only [sub_re,ofReal_re];linarith
  have hp : ContinuousAt (fun t : ℝ=>phase (r-(t:ℂ))) t :=
    (phase_analytic hs).continuousAt.comp (f:=fun t : ℝ=>r-(t:ℂ)) (by fun_prop)
  have hc : ContinuousAt (fun t : ℝ=>(β:ℂ)*(phase (r-(t:ℂ))-phase r)) t :=
    continuousAt_const.mul (hp.sub continuousAt_const)
  exact hc.cexp.continuousWithinAt

theorem kernel_continuousOn (β : ℝ) {r : ℂ} (hr : r.re<0) :
    ContinuousOn (kernel β r) (Ici (0:ℝ)) :=
  (continuousOn_const.sub (damping_continuousOn β hr)).div_const (β:ℂ)

end RWZ.NonLatticeCutPole.Far
