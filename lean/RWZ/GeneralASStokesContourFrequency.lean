import RWZ.GeneralASStokesContourParameters

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1400000

noncomputable def gascPair (ell : ℕ) (s : ℂ) : ℂ :=
  wronskian (bankDerivativeUPState .axial ell 1 s 1).1
    (bankDerivativeUPState .axial ell 1 s 1).2
    (bankDerivativeUPState .axial ell (-1) s 1).1
    (bankDerivativeUPState .axial ell (-1) s 1).2

/-- Complex extension of the ACTUAL real NIA strength; its argument is
nu, not the Laplace frequency s=-nu. The order is right then left. -/
noncomputable def gascQ (ell : ℕ) (ν : ℂ) : ℂ :=
  Complex.I*gascPair ell (-ν)/(-2*ν)

theorem gasc_pair_analytic (ell : ℕ) (hell : 2≤ell) : AnalyticAt ℂ (gascPair ell) (waeAS ell) := by
  have hp := wae_up_germ_analytic .axial ell hell (Or.inl rfl) 1
  have hm := wae_up_germ_analytic .axial ell hell (Or.inr rfl) 1
  have p0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hp
  have p1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hp
  have m0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hm
  have m1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hm
  exact (p0.mul m1).sub (m0.mul p1)

theorem gasc_q_analytic (ell : ℕ) (hell : 2≤ell) : AnalyticAt ℂ (gascQ ell) (gascGamma ell) := by
  have hp := (gasc_pair_analytic ell hell).comp (f:=fun z:ℂ => -z) (x:=(gascGamma ell:ℂ)) (analyticAt_id.neg : AnalyticAt ℂ (fun z:ℂ => -z) (gascGamma ell))
  exact (analyticAt_const.mul hp).div (analyticAt_const.mul analyticAt_id) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (gasc_gamma_positive ell hell).ne'))

theorem gasc_pair_at_AS (ell : ℕ) (hell : 2≤ell) : gascPair ell (waeAS ell) = 0 := by
  rw [gascPair,wae_up_germ_at_AS .axial ell hell (Or.inl rfl),
    wae_up_germ_at_AS .axial ell hell (Or.inr rfl),waeAS,
    as_outgoing_actual_global_state ell hell (Or.inl rfl),as_outgoing_actual_global_state ell hell (Or.inr rfl)]
  simp [wronskian]

theorem gasc_q_at_AS (ell : ℕ) (hell : 2≤ell) : gascQ ell (gascGamma ell) = 0 := by
  change Complex.I*gascPair ell (waeAS ell)/(-2*(gascGamma ell:ℂ))=0
  rw [gasc_pair_at_AS ell hell]
  simp

theorem gasc_q_actual (ell : ℕ) (hell : 2≤ell) {ν : ℝ} (hν : 0<ν) :
    gascQ ell (ν:ℂ) = (niaStrengthReal .axial ell ν:ℂ) := by
  rw [gascQ,gascPair,
    strength_derivative_real_state .axial ell hell (Or.inl rfl) hν (by norm_num : (0:ℝ)<1),
    strength_derivative_real_state .axial ell hell (Or.inr rfl) hν (by norm_num : (0:ℝ)<1)]
  simpa [RightJost.piaStrength,RightJost.piaPairW,mul_div_assoc] using
    cut_strength_i_pia_real .axial ell hell hν

noncomputable def gascQPrime (ell : ℕ) : ℝ := (deriv (gascQ ell) (gascGamma ell)).re

theorem gasc_q_derivative (ell : ℕ) (hell : 2≤ell) :
    HasDerivAt (niaStrengthReal .axial ell) (gascQPrime ell) (gascGamma ell) := by
  have hd := (gasc_q_analytic ell hell).differentiableAt.hasDerivAt.real_of_complex
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
  exact (congrArg Complex.re (gasc_q_actual ell hell hν)).symm

theorem gasc_q_derivative_real (ell : ℕ) (hell : 2≤ell) :
    deriv (gascQ ell) (gascGamma ell) = (gascQPrime ell:ℂ) := by
  have hc := (gasc_q_analytic ell hell).differentiableAt.hasDerivAt.comp_ofReal
  have hr := (gasc_q_derivative ell hell).ofReal_comp
  apply hc.unique
  apply hr.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
  exact gasc_q_actual ell hell hν

theorem gasc_q_zero (ell : ℕ) (hell : 2≤ell) : niaStrengthReal .axial ell (gascGamma ell) = 0 := by
  have hh := gasc_q_actual ell hell (gasc_gamma_positive ell hell)
  norm_num only [Complex.ofReal_ofNat] at hh
  rw [gasc_q_at_AS ell hell] at hh
  exact_mod_cast hh.symm


end RWZ
