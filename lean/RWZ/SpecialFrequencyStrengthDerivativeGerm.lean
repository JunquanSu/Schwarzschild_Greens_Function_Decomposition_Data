import RWZ.SpecialFrequencyBankDerivatives
import RWZ.CutStrengthReality
import Mathlib.Analysis.Complex.RealDeriv

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1400000

noncomputable def strengthDerivativePair (s : ℂ) : ℂ :=
  wronskian (bankDerivativeUPState .axial 2 1 s 1).1
    (bankDerivativeUPState .axial 2 1 s 1).2
    (bankDerivativeUPState .axial 2 (-1) s 1).1
    (bankDerivativeUPState .axial 2 (-1) s 1).2

/-- Complex extension of the ACTUAL real NIA strength; its argument is
nu, not the Laplace frequency s=-nu. The order is right then left. -/
noncomputable def strengthDerivativeQ (ν : ℂ) : ℂ :=
  Complex.I*strengthDerivativePair (-ν)/(-2*ν)

theorem strength_derivative_pair_analytic : AnalyticAt ℂ strengthDerivativePair (-4) := by
  have hp := bank_derivative_UP_disk .axial 2 (by norm_num) (Or.inl rfl) 1 (-4) (by simp)
  have hm := bank_derivative_UP_disk .axial 2 (by norm_num) (Or.inr rfl) 1 (-4) (by simp)
  have p0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hp
  have p1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hp
  have m0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hm
  have m1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hm
  exact (p0.mul m1).sub (m0.mul p1)

theorem strength_derivative_Q_analytic : AnalyticAt ℂ strengthDerivativeQ 4 := by
  have hp := strength_derivative_pair_analytic.comp (analyticAt_id.neg : AnalyticAt ℂ (fun z:ℂ => -z) 4)
  exact (analyticAt_const.mul hp).div (analyticAt_const.mul analyticAt_id) (by norm_num)

theorem strength_derivative_pair_at_AS : strengthDerivativePair (-4) = 0 := by
  rw [strengthDerivativePair,bank_derivative_UP_at_AS .axial 2 (by norm_num) (Or.inl rfl),
    bank_derivative_UP_at_AS .axial 2 (by norm_num) (Or.inr rfl),
    co_actual_global_state (Or.inl rfl),co_actual_global_state (Or.inr rfl)]
  simp [wronskian]

theorem strength_derivative_Q_at_AS : strengthDerivativeQ 4 = 0 := by
  simp [strengthDerivativeQ,strength_derivative_pair_at_AS]

/-- Closed-bank identification holds along the actual real cut, not just
on a strict lateral sector. Both rows retain the physical X derivative. -/
theorem strength_derivative_real_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ ν X : ℝ} (hσ : σ=1 ∨ σ=-1) (hν : 0<ν) (hX : 0<X) :
    bankDerivativeUPState p ell σ (-(ν:ℂ)) X =
      (RightJost.value p ell σ (-(ν:ℂ)) X,RightJost.first p ell σ (-(ν:ℂ)) X) := by
  have hsd : -(ν:ℂ) ∈ ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
    change 0 < (ExteriorCollar.damping (-(ν:ℂ)) bankDerivativeTilt σ).re
    simp [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re]
    nlinarith
  have hn : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd : 0 ≤ (ExteriorJost.damping (-(ν:ℂ)) σ).re := by
    simpa only [←Complex.ofReal_neg] using (show 0 ≤ (ExteriorJost.damping ((-ν:ℝ):ℂ) σ).re by
      rw [RightJost.real_parameter_damping])
  exact (bank_derivative_UP_overlap p ell hell hσ hsd hn hd X).trans
    (ContinuedUP.state_eq_spatial p ell hell hσ hn hd hX)

theorem strength_derivative_Q_actual {ν : ℝ} (hν : 0<ν) :
    strengthDerivativeQ (ν:ℂ) = (niaStrengthReal .axial 2 ν:ℂ) := by
  rw [strengthDerivativeQ,strengthDerivativePair,
    strength_derivative_real_state .axial 2 (by norm_num) (Or.inl rfl) hν (by norm_num : (0:ℝ)<1),
    strength_derivative_real_state .axial 2 (by norm_num) (Or.inr rfl) hν (by norm_num : (0:ℝ)<1)]
  simpa [RightJost.piaStrength,RightJost.piaPairW,mul_div_assoc] using
    cut_strength_i_pia_real .axial 2 (by norm_num) hν

noncomputable def strengthDerivativeActual : ℝ := (deriv strengthDerivativeQ 4).re

theorem strength_derivative_actual_exists :
    HasDerivAt (niaStrengthReal .axial 2) strengthDerivativeActual 4 := by
  have hd := strength_derivative_Q_analytic.differentiableAt.hasDerivAt.real_of_complex
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
  exact (congrArg Complex.re (strength_derivative_Q_actual hν)).symm

theorem strength_derivative_complex_real :
    deriv strengthDerivativeQ 4 = (strengthDerivativeActual:ℂ) := by
  have hc := strength_derivative_Q_analytic.differentiableAt.hasDerivAt.comp_ofReal
  have hr := strength_derivative_actual_exists.ofReal_comp
  apply hc.unique
  apply hr.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
  exact strength_derivative_Q_actual hν

theorem strength_derivative_actual_zero : niaStrengthReal .axial 2 4 = 0 := by
  have hh := strength_derivative_Q_actual (by norm_num : (0:ℝ)<4)
  norm_num only [Complex.ofReal_ofNat] at hh
  rw [strength_derivative_Q_at_AS] at hh
  exact_mod_cast hh.symm

/-- Every differentiation factor is explicit: nu=-s and -2nu=-8.
No conclusion about the derivative being nonzero is included. -/
theorem strength_derivative_pair_formula :
    (strengthDerivativeActual:ℂ) = Complex.I*deriv strengthDerivativePair (-4)/8 := by
  have hp := strength_derivative_pair_analytic.differentiableAt.hasDerivAt
  have hc := hp.comp 4 (hasDerivAt_id (4:ℂ)).neg
  have hd := ((hasDerivAt_const (4:ℂ) Complex.I).mul hc).div
    ((hasDerivAt_const (4:ℂ) (-2:ℂ)).mul (hasDerivAt_id (4:ℂ))) (by norm_num)
  have he : deriv strengthDerivativeQ 4 = Complex.I*deriv strengthDerivativePair (-4)/8 := by
    rw [show strengthDerivativeQ = (fun ν:ℂ => Complex.I*strengthDerivativePair (-ν)/(-2*ν)) from rfl]
    change deriv (fun y:ℂ => Complex.I*(strengthDerivativePair ∘ Neg.neg) y/(-2*id y)) 4 = _
    rw [hd.deriv]
    simp only [Function.comp_apply,id_eq,strength_derivative_pair_at_AS,zero_mul,mul_zero,zero_add,sub_zero]
    ring
  exact strength_derivative_complex_real.symm.trans he

end RWZ
