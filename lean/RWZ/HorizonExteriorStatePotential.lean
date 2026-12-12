import RWZ.HorizonExteriorStateSheet

/-! Both physical parity potentials on the full open horizontal strip.
The extra Zerilli denominator is explicitly excluded on each actual branch. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonExteriorStateQ (p : Parity) (ell : ℕ) (X : ℂ) : ℂ :=
  exteriorRadialQ p ell (horizonExteriorStateRho X)

theorem horizon_exterior_state_q_left (p : Parity) (ell : ℕ) {X : ℂ} (hX : X.re<0) :
    horizonExteriorStateQ p ell X=horizonArcPotentialSeries p ell (-Complex.exp X) := by
  cases p <;> simp only [horizonExteriorStateQ,horizon_exterior_state_rho_left hX,
    exteriorRadialQ,horizonArcPotentialSeries,physicalComplexRW,physicalComplexZerilli]

theorem horizon_exterior_state_q_right (p : Parity) (ell : ℕ) {X : ℂ} (hX : 0<X.re) :
    horizonExteriorStateQ p ell X=exteriorPotential p ell X := by
  simp only [horizonExteriorStateQ,horizon_exterior_state_rho_right hX,
    exteriorPotential,exterior_analytic_rho_right X hX]

theorem horizon_exterior_state_rho_nonzero {X : ℂ} (hX : X∈horizonExteriorStateStrip) :
    horizonExteriorStateRho X≠0 :=
  exterior_slit_rho_ne_zero (horizon_exterior_state_inverse hX).1

theorem horizon_exterior_state_z_denominator {lam : ℝ} (hlam : 1≤lam)
    {X : ℂ} (hX : X∈horizonExteriorStateStrip) :
    2*(lam:ℂ)*horizonExteriorStateRho X+3≠0 := by
  have hl : 0<lam := by linarith
  rcases lt_trichotomy X.re 0 with hleft|he|hright
  · rw [horizon_exterior_state_rho_left hleft]
    apply horizon_exterior_germ_z_denominator _ hl
    exact physical_complex_rho_re_positive _ (by
      rw [norm_neg,Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hleft)
  · rw [horizon_exterior_state_rho_axis he]
    exact horizon_exterior_germ_z_denominator (horizon_exterior_axis_rho_positive hX) hl
  · rw [horizon_exterior_state_rho_right hright,←exterior_analytic_rho_right X hright]
    exact exterior_analytic_z_denominator hlam X (Or.inl hright)

theorem horizon_exterior_state_q_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    AnalyticOnNhd ℂ (horizonExteriorStateQ p ell) horizonExteriorStateStrip := by
  intro X hX
  have hr := horizon_exterior_state_rho_analytic X hX
  have hn := horizon_exterior_state_rho_nonzero hX
  cases p with
  | axial =>
    unfold horizonExteriorStateQ exteriorRadialQ complexRWPotential
    exact ((hr.sub analyticAt_const).mul (analyticAt_const.mul hr |>.sub analyticAt_const)).div
      (hr.pow 4) (pow_ne_zero 4 hn)
  | polar =>
    have hl : 1≤(multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    have hz := horizon_exterior_state_z_denominator hl hX
    unfold horizonExteriorStateQ exteriorRadialQ complexZerilliPotential
    apply AnalyticAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (pow_ne_zero 4 hn) (pow_ne_zero 2 hz)

end RWZ
