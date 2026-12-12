import RWZ.NonASStripIncidenceBase

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex ExteriorJost
open scoped Topology

def halfStrip (upper : Bool) : Set ℂ := horizonExteriorStateStrip∩NegativeRadialCharts.domain upper

theorem half_strip_open (upper : Bool) : IsOpen (halfStrip upper) :=
  horizon_exterior_state_strip_open.inter (NegativeRadialCharts.domain_open upper)

theorem half_strip_convex (upper : Bool) : Convex ℝ (halfStrip upper) :=
  horizon_exterior_bridge_strip_convex.inter (NegativeRadialCharts.domain_convex upper)

theorem actual_strip_rho_domain {upper : Bool} {X : ℂ} (hX : X∈halfStrip upper) :
    horizonExteriorStateRho X∈NegativeRadialCharts.domain upper := by
  have hi := horizon_exterior_state_inverse hX.1
  cases upper with
  | false =>
    have hx : X.im<0 := hX.2
    exact NegativeRadialBank.tortoise_negative_im (by rw [hi.2];exact hx)
  | true =>
    have hx : 0<X.im := hX.2
    exact exterior_tortoise_positive_im hi.1 (by rw [hi.2];exact hx)

noncomputable def radialValue (L : ℝ) (N : ℕ) (upper : Bool) (X : ℂ) : ℂ :=
  NegativeRadialCharts.value L N upper (horizonExteriorStateRho X)
noncomputable def radialFirst (L : ℝ) (N : ℕ) (upper : Bool) (X : ℂ) : ℂ :=
  NegativeRadialCharts.first L N upper (horizonExteriorStateRho X)

theorem actual_radial_value_analytic (L : ℝ) (N : ℕ) (upper : Bool) :
    AnalyticOnNhd ℂ (radialValue L N upper) (halfStrip upper) := by
  intro X hX
  exact (NegativeRadialCharts.value_analytic L N upper _ (actual_strip_rho_domain hX)).comp
    (horizon_exterior_state_rho_analytic X hX.1)

theorem actual_radial_first_analytic (L : ℝ) (N : ℕ) (upper : Bool) :
    AnalyticOnNhd ℂ (radialFirst L N upper) (halfStrip upper) := by
  intro X hX
  exact (NegativeRadialCharts.first_analytic L N upper _ (actual_strip_rho_domain hX)).comp
    (horizon_exterior_state_rho_analytic X hX.1)

theorem actual_right_rho_dictionary {X : ℂ} (hX : 0<X.re) :
    horizonExteriorStateRho X=exteriorAnalyticRho X := by
  rw [horizon_exterior_state_rho_right hX,exterior_analytic_rho_right X hX]

noncomputable def testPoint (upper : Bool) : ℂ := 1+(NegativeRadialCharts.sign upper:ℂ)*Complex.I

theorem test_point_right (upper : Bool) : 0<(testPoint upper).re := by
  cases upper <;> norm_num [testPoint,NegativeRadialCharts.sign]

theorem test_point_mem (upper : Bool) : testPoint upper∈halfStrip upper := by
  have hpi : 1<Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · cases upper <;> simp only [testPoint,NegativeRadialCharts.sign,Bool.false_eq_true,if_false,if_true,
      horizonExteriorStateStrip,mem_setOf_eq,mem_Ioo,Complex.add_im,Complex.one_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    all_goals (norm_num; constructor <;> linarith)
  · cases upper <;> norm_num [testPoint,NegativeRadialCharts.sign,NegativeRadialCharts.domain]

end RWZ.NonASStripIncidence
