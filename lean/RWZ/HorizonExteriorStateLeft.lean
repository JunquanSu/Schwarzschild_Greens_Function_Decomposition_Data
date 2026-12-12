import RWZ.HorizonExteriorStatePotential
import RWZ.HorizonArcEnvelope

/-! ACTUAL convergent physical Frobenius state in the entire left
halfplane. The radial ODE needs nonresonance; analyticity of its assigned
spatial function alone does not assert that ODE at resonance. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonExteriorStateLeftH (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s X : ℂ) : ℂ := physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s X

noncomputable def horizonExteriorStateLeftFirst (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s X : ℂ) : ℂ := physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w s X

theorem horizon_exterior_state_left_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) {X : ℂ} (hX : X.re<0) :
    HasDerivAt (horizonExteriorStateLeftH p ell hell s)
      (horizonExteriorStateLeftFirst p ell hell s X) X := by
  have hz : ‖-Complex.exp X‖<1 := by
    rw [norm_neg,Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hdom⟩ := physical_taylor_evaluation_majorant
    (horizon_arc_input_analytic p ell hell) hz
  exact physical_frobenius_horizon_derivative _ s X hC hR
    (by simpa only [horizon_arc_input_coefficients] using hw) hdom

theorem horizon_exterior_state_left_system (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : HorizonNonresonant s) {X : ℂ} (hX : X.re<0) :
    HasDerivAt (horizonExteriorStateLeftH p ell hell s)
      (horizonExteriorStateLeftFirst p ell hell s X) X ∧
    HasDerivAt (horizonExteriorStateLeftFirst p ell hell s)
      ((s^2+horizonExteriorStateQ p ell X)*horizonExteriorStateLeftH p ell hell s X) X := by
  have hz : ‖-Complex.exp X‖<1 := by
    rw [norm_neg,Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hdom⟩ := physical_taylor_evaluation_majorant
    (horizon_arc_input_analytic p ell hell) hz
  have hw' : ∀ j, ‖(horizonArcExpansion p ell hell).w j‖≤C*R^j := by
    simpa only [horizon_arc_input_coefficients] using hw
  have hd := physical_frobenius_horizon_state_derivative _ s X
    (horizonArcExpansion p ell hell).zero hs hC hR hw' hdom
  have ht : (∑' j, (horizonArcExpansion p ell hell).w j*(-Complex.exp X)^j)=
      horizonArcPotentialSeries p ell (-Complex.exp X) := by
    rw [horizon_arc_input_coefficients]
    exact (physical_taylor_hasSum_unit_disk (horizon_arc_input_analytic p ell hell) hz).tsum_eq
  rw [ht,←horizon_exterior_state_q_left p ell hX] at hd
  exact ⟨horizon_exterior_state_left_derivative p ell hell s hX,hd⟩

theorem horizon_exterior_state_left_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) : AnalyticOnNhd ℂ (horizonExteriorStateLeftH p ell hell s) {X | X.re<0} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_re continuous_const)
  intro X hX
  exact (horizon_exterior_state_left_derivative p ell hell s hX).differentiableAt.differentiableWithinAt

theorem horizon_exterior_state_left_real_rows (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : HorizonNonresonant s) {X : ℝ} (hX : X<0) :
    horizonExteriorStateLeftH p ell hell s (X:ℂ)=canonicalHorizon (horizonArcExpansion p ell hell) s X ∧
    horizonExteriorStateLeftFirst p ell hell s (X:ℂ)=
      deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X := by
  have hd := (horizon_exterior_state_left_derivative p ell hell s (X:=(X:ℂ)) hX).comp_ofReal
  have he : canonicalHorizon (horizonArcExpansion p ell hell) s =ᶠ[𝓝 X]
      (fun Y : ℝ => horizonExteriorStateLeftH p ell hell s (Y:ℂ)) := by
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact horizon_arc_physical_series p ell hell s hs Y hY
  exact ⟨(horizon_arc_physical_series p ell hell s hs X hX).symm,
    hd.deriv.symm.trans he.deriv_eq.symm⟩

end RWZ
