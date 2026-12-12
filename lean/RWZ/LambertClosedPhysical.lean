import RWZ.LambertBoundary

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

noncomputable def closedComplexRho (z : ℂ) : ℂ := 1-closedLambertT z

theorem closed_complex_rho_continuous :
    ContinuousOn closedComplexRho (Metric.closedBall (0:ℂ) 1) :=
  continuousOn_const.sub closed_lambert_continuous

theorem closed_complex_rho_eq_open (z : ℂ) (hz : ‖z‖ < 1) :
    closedComplexRho z = physicalComplexRho z := by
  simp only [closedComplexRho,physicalComplexRho,closed_lambert_eq_open z hz]

theorem closed_complex_rho_critical : closedComplexRho 1 = 0 := by
  simp [closedComplexRho,closed_lambert_critical]

theorem closed_complex_rho_re_positive (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    0 < (closedComplexRho z).re := by
  have hc := closed_lambert_spec z hz
  have hnorm := lambert_closed_root_strict hz hz1 hc.1 hc.2
  unfold closedComplexRho
  simp only [sub_re,one_re]
  linarith [Complex.re_le_norm (closedLambertT z)]

theorem closed_complex_rho_ne_zero (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    closedComplexRho z ≠ 0 := by
  intro he
  have h := closed_complex_rho_re_positive z hz hz1
  rw [he] at h
  simpa using h

theorem closed_complex_rho_inverse (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (1-closedComplexRho z)*Complex.exp (closedComplexRho z) = z := by
  simpa only [lambertForward,closedComplexRho,sub_sub_cancel] using closed_lambert_forward z hz

theorem closed_zerilli_pole_excluded {lam : ℝ} (hlam : 0 < lam)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    2*(lam:ℂ)*closedComplexRho z+3 ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hp := closed_complex_rho_re_positive z hz hz1
  norm_num at hr
  nlinarith [mul_pos hlam hp]

noncomputable def closedComplexRW (L : ℝ) (z : ℂ) : ℂ := complexRWPotential L (closedComplexRho z)
noncomputable def closedComplexZerilli (lam : ℝ) (z : ℂ) : ℂ := complexZerilliPotential lam (closedComplexRho z)

theorem closed_complex_rw_eq_open (L : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    closedComplexRW L z = physicalComplexRW L z := by
  simp only [closedComplexRW,physicalComplexRW,closed_complex_rho_eq_open z hz]

theorem closed_complex_zerilli_eq_open (lam : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    closedComplexZerilli lam z = physicalComplexZerilli lam z := by
  simp only [closedComplexZerilli,physicalComplexZerilli,closed_complex_rho_eq_open z hz]

/-- Actual physical potential continuity on the closed disk away from its
unique critical endpoint. The source branch and pole exclusions are proved. -/
theorem closed_complex_rw_continuous (L : ℝ) :
    ContinuousOn (closedComplexRW L) (Metric.closedBall (0:ℂ) 1\{1}) := by
  have hρ : ContinuousOn closedComplexRho (Metric.closedBall (0:ℂ) 1\{1}) :=
    closed_complex_rho_continuous.mono Set.diff_subset
  unfold closedComplexRW complexRWPotential
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    exact pow_ne_zero 4 (closed_complex_rho_ne_zero z
      (by simpa only [mem_closedBall,dist_zero_right] using hz.1)
      (by simpa only [mem_singleton_iff] using hz.2))

theorem closed_complex_zerilli_continuous {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (closedComplexZerilli lam) (Metric.closedBall (0:ℂ) 1\{1}) := by
  have hρ : ContinuousOn closedComplexRho (Metric.closedBall (0:ℂ) 1\{1}) :=
    closed_complex_rho_continuous.mono Set.diff_subset
  unfold closedComplexZerilli complexZerilliPotential
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    have hd : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz.1
    have hz1 : z ≠ 1 := by simpa only [mem_singleton_iff] using hz.2
    exact mul_ne_zero (pow_ne_zero 4 (closed_complex_rho_ne_zero z hd hz1))
      (pow_ne_zero 2 (closed_zerilli_pole_excluded hlam z hd hz1))
end RWZ
