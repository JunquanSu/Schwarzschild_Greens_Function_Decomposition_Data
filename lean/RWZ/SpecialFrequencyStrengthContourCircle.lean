import RWZ.SpecialFrequencyStrengthContourDensityPrimitive

namespace RWZ
open Set Filter Metric Complex
open scoped Topology
set_option maxHeartbeats 2000000

theorem strength_contour_sphere_regular {R:ℝ} (hR:2<R) {z:ℂ} (hz:z∈sphere (0:ℂ) R) :
    z≠0 ∧ z-1≠0 := by
  have hn : ‖z‖=R := by simpa [mem_sphere,dist_eq_norm] using hz
  constructor
  · intro hh; rw [hh,norm_zero] at hn; linarith
  · intro hh
    have he : z=1 := by linear_combination hh
    rw [he,norm_one] at hn
    linarith

/-- An ACTUAL circle integral of the source density, proved from a
finite exact rational primitive and Cauchy's simple-pole formula. CAS
residue values are not premises. The relation to physical bank paths is
a separate consumer. -/
theorem strength_contour_actual_circle_integral {R:ℝ} (hR:2<R) :
    (∮ z in C((0:ℂ),R), strengthDerivativeDensity z) =
      2*Real.pi*Complex.I*(strengthContourLog0+Complex.exp 8*strengthContourLog1) := by
  let g := fun z:ℂ => Complex.exp (8*z)*(8*strengthContourRational z+strengthContourRationalPrime z)
  let e := fun z:ℂ => Complex.exp (8*z)
  have hR0 : 0≤R := by linarith
  have hr (z:ℂ) (hz:z∈sphere (0:ℂ) R) := strength_contour_sphere_regular hR hz
  have hD : ContinuousOn strengthDerivativeDensity (sphere (0:ℂ) R) :=
    fun z hz => (strength_contour_density_analytic (hr z hz).1 (hr z hz).2).continuousAt.continuousWithinAt
  have he : Continuous e := by dsimp [e]; fun_prop
  have h0 : ContinuousOn (fun z:ℂ => strengthContourLog0*e z/z) (sphere (0:ℂ) R) :=
    (continuous_const.mul he).continuousOn.div continuousOn_id (fun z hz => (hr z hz).1)
  have h1 : ContinuousOn (fun z:ℂ => strengthContourLog1*e z/(z-1)) (sphere (0:ℂ) R) :=
    (continuous_const.mul he).continuousOn.div (continuousOn_id.sub continuousOn_const) (fun z hz => (hr z hz).2)
  have hg : ContinuousOn g (sphere (0:ℂ) R) := by
    apply ((hD.sub h0).sub h1).congr
    intro z hz
    change g z=strengthDerivativeDensity z-strengthContourLog0*e z/z-strengthContourLog1*e z/(z-1)
    rw [strength_contour_density_decomposition (hr z hz).1 (hr z hz).2]
    dsimp [g,e]
    ring
  have hiG := hg.circleIntegrable hR0
  have hi0 := h0.circleIntegrable hR0
  have hi1 := h1.circleIntegrable hR0
  have hg0 : (∮ z in C((0:ℂ),R),g z)=0 := by
    exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR0
      (fun z hz => (strength_contour_exact_derivative (hr z hz).2).hasDerivWithinAt)
  have hE : Differentiable ℂ e := by dsimp [e]; fun_prop
  have hc0 := hE.differentiableOn.circleIntegral_sub_inv_smul
    (c:=(0:ℂ)) (R:=R) (w:=(0:ℂ)) (by simp [mem_ball]; linarith)
  have hc1 := hE.differentiableOn.circleIntegral_sub_inv_smul
    (c:=(0:ℂ)) (R:=R) (w:=(1:ℂ)) (by simp [mem_ball]; linarith)
  have he0 : (∮ z in C((0:ℂ),R),e z/z)=2*Real.pi*Complex.I := by
    simpa only [smul_eq_mul,sub_zero,inv_mul_eq_div,e,mul_zero,Complex.exp_zero,mul_one] using hc0
  have he1 : (∮ z in C((0:ℂ),R),e z/(z-1))=2*Real.pi*Complex.I*Complex.exp 8 := by
    simpa only [smul_eq_mul,inv_mul_eq_div,e,mul_one] using hc1
  calc
    _ = ∮ z in C((0:ℂ),R), (g z+strengthContourLog0*e z/z)+strengthContourLog1*e z/(z-1) := by
      apply circleIntegral.integral_congr hR0
      intro z hz
      exact strength_contour_density_decomposition (hr z hz).1 (hr z hz).2
    _ = _ := by
      have hsum := circleIntegral.integral_add (hiG.add hi0) hi1
      have hsum0 := circleIntegral.integral_add hiG hi0
      simp only [Pi.add_apply] at hsum hsum0
      rw [hsum,hsum0,hg0]
      simp_rw [mul_div_assoc]
      rw [circleIntegral.integral_const_mul,circleIntegral.integral_const_mul,he0,he1]
      ring

noncomputable def strengthContourResidueSum : ℝ :=
  (-1356677505225-94501215*Real.exp 8)/274877906944

theorem strength_contour_residue_sum_negative : strengthContourResidueSum<0 := by
  dsimp [strengthContourResidueSum]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  nlinarith [Real.exp_pos 8]

theorem strength_contour_residue_sum_cast :
    strengthContourLog0+Complex.exp 8*strengthContourLog1=(strengthContourResidueSum:ℂ) := by
  simp only [strengthContourLog0,strengthContourLog1,strengthContourResidueSum,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_exp]
  ring

theorem strength_contour_circle_nonzero {R:ℝ} (hR:2<R) :
    (∮ z in C((0:ℂ),R),strengthDerivativeDensity z)≠0 := by
  rw [strength_contour_actual_circle_integral hR,strength_contour_residue_sum_cast]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr strength_contour_residue_sum_negative.ne)

end RWZ
