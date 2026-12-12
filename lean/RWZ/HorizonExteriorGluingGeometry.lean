import RWZ.LambertClosedPhysical
import RWZ.ExteriorInverseBranch

/-! Actual closed-disk horizon root on the open imaginary-axis strip.
Principal-Log sheet selection is proved from radial geometry and a strict
imaginary strip bound, not inferred from equality of exponentials alone. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonExteriorAxisSource (y : ℝ) : ℂ :=
  -Complex.exp ((y:ℂ)*Complex.I)

noncomputable def horizonExteriorAxisRho (y : ℝ) : ℂ :=
  closedComplexRho (horizonExteriorAxisSource y)

theorem horizon_exterior_axis_source_norm (y : ℝ) : ‖horizonExteriorAxisSource y‖=1 := by
  simp [horizonExteriorAxisSource,Complex.norm_exp]

theorem horizon_exterior_axis_source_not_critical {y : ℝ} (hy : y ∈ Ioo (-Real.pi) Real.pi) :
    horizonExteriorAxisSource y ≠ 1 := by
  intro h
  have he : Complex.exp ((y:ℂ)*Complex.I)=Complex.exp ((Real.pi:ℂ)*Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    change -Complex.exp ((y:ℂ)*Complex.I)=1 at h
    linear_combination -h
  have hi := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x:=(y:ℂ)*Complex.I) (y:=(Real.pi:ℂ)*Complex.I)
    (by simpa using hy.1) (by simpa using hy.2.le)
    (by simp; linarith [Real.pi_pos]) (by simp) he
  have hh := congrArg Complex.im hi
  norm_num at hh
  linarith [hy.2]

/-- Unit source roots away from the critical source cannot lie on the
negative-real radial Log cut. Strict exp convexity rules out that cut. -/
theorem horizon_exterior_closed_radial_slit {z : ℂ} (hz : ‖z‖=1) (hz1 : z≠1) :
    closedComplexRho z-1 ∈ Complex.slitPlane := by
  let T := closedLambertT z
  have spec := closed_lambert_spec z hz.le
  have hT : ‖T‖<1 := lambert_closed_root_strict hz.le hz1 spec.1 spec.2
  by_contra hs
  change ¬ (0 < (closedComplexRho z-1).re ∨ (closedComplexRho z-1).im≠0) at hs
  push_neg at hs
  have hr : 0 ≤ T.re := by simpa [closedComplexRho,T] using hs.1
  have him : T.im=0 := by simpa [closedComplexRho,T] using hs.2
  have hreal : T=(T.re:ℂ) := Complex.ext rfl (by simpa using him)
  have hn : ‖T‖=T.re := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using congrArg norm hreal
  have he := congrArg norm spec.2
  change ‖T‖=‖z*Complex.exp (T-1)‖ at he
  rw [norm_mul,Complex.norm_exp,hz,one_mul,hn] at he
  simp only [Complex.sub_re,Complex.one_re] at he
  have hne : T.re-1≠0 := by rw [hn] at hT; linarith
  have hstrict := Real.add_one_lt_exp hne
  linarith

/-- On the closed unit radial disk, the principal tortoise image stays
strictly inside the imaginary strip once the radial cut is excluded. -/
theorem horizon_exterior_radial_image_strip {u : ℂ} (hu : u ∈ Complex.slitPlane) (hn : ‖u‖≤1) :
    -Real.pi < u.im+Complex.arg u ∧ u.im+Complex.arg u<Real.pi := by
  have hlo := Complex.neg_pi_lt_arg u
  have hhi : Complex.arg u<Real.pi := lt_of_le_of_ne (Complex.arg_le_pi u)
    (Complex.slitPlane_arg_ne_pi hu)
  have he := Complex.norm_mul_sin_arg u
  constructor
  · by_cases hi : 0 ≤ u.im
    · linarith
    · have hs : Real.sin (Complex.arg u) ≤ 0 := by
        by_contra hh
        have hp := mul_nonneg (norm_nonneg u) (le_of_lt (lt_of_not_ge hh))
        linarith
      have hm := mul_le_mul_of_nonpos_right hn hs
      have hsin := Real.sin_lt (show 0<Real.pi+Complex.arg u by linarith)
      simp only [Real.sin_add,Real.sin_pi,Real.cos_pi,zero_mul,neg_one_mul,zero_add] at hsin
      nlinarith
  · by_cases hi : u.im ≤ 0
    · linarith
    · have hs : 0 ≤ Real.sin (Complex.arg u) := by
        apply le_of_not_gt
        intro hh
        have hp := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg u) hh.le
        linarith
      have hm := mul_le_mul_of_nonneg_right hn hs
      have hsin := Real.sin_lt (show 0<Real.pi-Complex.arg u by linarith)
      rw [Real.sin_pi_sub] at hsin
      nlinarith

theorem horizon_exterior_axis_radial_slit {y : ℝ} (hy : y ∈ Ioo (-Real.pi) Real.pi) :
    horizonExteriorAxisRho y-1 ∈ Complex.slitPlane :=
  horizon_exterior_closed_radial_slit (horizon_exterior_axis_source_norm y)
    (horizon_exterior_axis_source_not_critical hy)

theorem horizon_exterior_axis_rho_positive {y : ℝ} (hy : y ∈ Ioo (-Real.pi) Real.pi) :
    0 < (horizonExteriorAxisRho y).re :=
  closed_complex_rho_re_positive _ (horizon_exterior_axis_source_norm y).le
    (horizon_exterior_axis_source_not_critical hy)

theorem horizon_exterior_axis_exp_inverse {y : ℝ} (hy : y ∈ Ioo (-Real.pi) Real.pi) :
    Complex.exp (exteriorComplexTortoise (horizonExteriorAxisRho y))=
      Complex.exp ((y:ℂ)*Complex.I) := by
  have hs := horizon_exterior_axis_radial_slit hy
  have hi := closed_complex_rho_inverse (horizonExteriorAxisSource y) (horizon_exterior_axis_source_norm y).le
  change (1-horizonExteriorAxisRho y)*Complex.exp (horizonExteriorAxisRho y)=horizonExteriorAxisSource y at hi
  rw [exteriorComplexTortoise,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hs)]
  calc
    _ = -((1-horizonExteriorAxisRho y)*Complex.exp (horizonExteriorAxisRho y)) := by ring
    _ = _ := by rw [hi]; simp [horizonExteriorAxisSource]

/-- Actual principal-Log identity, with its 2pi*i ambiguity eliminated by
the proved radial-image strip. No Log identity is supplied as a premise. -/
theorem horizon_exterior_axis_log_inverse {y : ℝ} (hy : y ∈ Ioo (-Real.pi) Real.pi) :
    exteriorComplexTortoise (horizonExteriorAxisRho y)=(y:ℂ)*Complex.I := by
  have hs := horizon_exterior_axis_radial_slit hy
  have hn : ‖horizonExteriorAxisRho y-1‖≤1 := by
    have h := (closed_lambert_spec (horizonExteriorAxisSource y) (horizon_exterior_axis_source_norm y).le).1
    simpa [horizonExteriorAxisRho,closedComplexRho] using h
  have hb := horizon_exterior_radial_image_strip hs hn
  have him : (exteriorComplexTortoise (horizonExteriorAxisRho y)).im=
      (horizonExteriorAxisRho y-1).im+Complex.arg (horizonExteriorAxisRho y-1) := by
    simp [exteriorComplexTortoise,Complex.log_im]
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [him]; exact hb.1)
    (by rw [him]; exact hb.2.le) (by simpa using hy.1) (by simpa using hy.2.le)
    (horizon_exterior_axis_exp_inverse hy)

theorem horizon_exterior_axis_rho_continuous : Continuous horizonExteriorAxisRho := by
  have hc : Continuous horizonExteriorAxisSource := by unfold horizonExteriorAxisSource; fun_prop
  exact closed_complex_rho_continuous.comp_continuous hc (fun y => by
    simpa only [Metric.mem_closedBall,dist_zero_right,horizon_exterior_axis_source_norm] using (le_rfl : (1:ℝ)≤1))

end RWZ
