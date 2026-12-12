import RWZ.LambertPhysical
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace RWZ.NegativeRadialJost
open Complex

/-- Negative radial chart; the ±i*pi physical-bank phase is deliberately
NOT inserted here and must be restored in the actual matching bridge. -/
noncomputable def phase (r : ℂ) : ℂ := r+Complex.log (1-r)
noncomputable def measureCoefficient (L : ℝ) (r : ℂ) : ℂ := ((L:ℂ)*r-3)/r^3
noncomputable def realPotential (L r : ℝ) : ℝ := (r-1)*(L*r-3)/r^4

/-- Exact actual RW potential times the tortoise Jacobian. -/
theorem actual_measure_identity (L : ℝ) {r : ℂ} (h0 : r≠0) (h1 : r-1≠0) :
    measureCoefficient L r=complexRWPotential L r*(r/(r-1)) := by
  unfold measureCoefficient complexRWPotential
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem actual_real_potential (L r : ℝ) : complexRWPotential L (r:ℂ)=(realPotential L r:ℂ) := by
  simp [complexRWPotential,realPotential]

theorem actual_negative_potential_positive {L r : ℝ} (hL : 0≤L) (hr : r<0) :
    0<realPotential L r := by
  unfold realPotential
  have hnum : L*r-3<0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hL hr.le]
  have hp : 0<r^4 := by
    convert pow_pos (neg_pos.mpr hr) 4 using 1
    ring
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) hnum) hp

theorem shifted_left {A t : ℝ} {r : ℂ} (hr : r.re< -A) (ht : 0≤t) :
    (r-(t:ℂ)).re< -A := by simp only [Complex.sub_re,Complex.ofReal_re];linarith

theorem shifted_norm_lower {A t : ℝ} {r : ℂ} (hr : r.re< -A) :
    A+t≤‖r-(t:ℂ)‖ := by
  have h := Complex.re_le_norm (-(r-(t:ℂ)))
  simp only [neg_re,sub_re,ofReal_re,norm_neg] at h
  linarith

theorem one_sub_norm_lower {A : ℝ} {r : ℂ} (hr : r.re< -A) : A+1≤‖1-r‖ := by
  have h := Complex.re_le_norm (1-r)
  simp only [sub_re,one_re] at h
  linarith

theorem far_radial_nonzero {A : ℝ} (hA : 0≤A) {r : ℂ} (hr : r.re< -A) : r≠0 := by
  intro he
  simp only [he,zero_re] at hr
  linarith

theorem one_sub_slit {r : ℂ} (hr : r.re<0) : 1-r∈Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [sub_re,one_re]
  linarith

theorem phase_analytic {r : ℂ} (hr : r.re<0) : AnalyticAt ℂ phase r :=
  analyticAt_id.add ((analyticAt_const.sub analyticAt_id).clog (one_sub_slit hr))

theorem phase_hasDeriv {r : ℂ} (hr : r.re<0) : HasDerivAt phase (r/(r-1)) r := by
  have h := (hasDerivAt_id r).add
    ((Complex.hasDerivAt_log (one_sub_slit hr)).comp r ((hasDerivAt_const r (1:ℂ)).sub (hasDerivAt_id r)))
  apply h.congr_deriv
  have hn : 1-r≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [sub_re,one_re,zero_re] at hh
    linarith
  have hn' : r-1≠0 := by intro he;apply hn;linear_combination -he
  field_simp (disch := simp [hn,hn']) [hn,hn']
  ring

end RWZ.NegativeRadialJost
