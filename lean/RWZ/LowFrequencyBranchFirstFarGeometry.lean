import RWZ.LowFrequencyBranchFirstFarFrame

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter ExteriorJost
open scoped Topology

/-- Uniform positive lower bound on the actual rho-1, derived from the
REAL part of the same inverse Log equation. No alternate sheet/root. -/
theorem actual_shifted_radial_lower {A : ℝ} (hA : 0 < A) {Z : ℂ} (hZ : Z.re=A) :
    min 1 (Real.exp (A-2)) ≤ ‖exteriorAnalyticRho Z-1‖ := by
  let r := exteriorAnalyticRho Z
  have hi := exterior_analytic_inverse Z (Or.inl (by change 0 < Z.re;rw[hZ];exact hA))
  have hn : 0 < ‖r-1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hi.1)
  have he : r.re+Real.log ‖r-1‖=A := by
    have hh := congrArg Complex.re hi.2
    simpa only [exteriorComplexTortoise,Complex.add_re,Complex.log_re,hZ] using hh
  by_cases hbig : 1 ≤ ‖r-1‖
  · exact (min_le_left _ _).trans hbig
  · have hs : ‖r-1‖ < 1 := lt_of_not_ge hbig
    have ht : ‖r‖ ≤ ‖r-1‖+1 := by
      simpa only [sub_add_cancel,norm_one] using norm_add_le (r-1) (1:ℂ)
    have hr : r.re ≤ 2 := by linarith [Complex.re_le_norm r]
    have hlog : A-2 ≤ Real.log ‖r-1‖ := by linarith
    have hx := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hn] at hx
    exact (min_le_right _ _).trans hx

/-- Actual rho-1 comparability on BOTH physical vertical rays. This is
needed for uniform relative logarithms in the nonzero-frequency kernel
comparison; it is stronger than merely rho-1 nonzero. -/
theorem actual_shifted_radial_comparable (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ u : ℝ, 0 ≤ u →
      c*(1+u) ≤ ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1‖ ∧
      ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1‖ ≤ C*(1+u) := by
  obtain ⟨cR,CR,_hcR,hCR,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  let c0 := min 1 (Real.exp (A-2))
  have hc0 : 0 < c0 := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨c0/(c0+Real.pi+1),CR+1,by positivity,by positivity,?_⟩
  intro σ hσ u hu
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hline : (exteriorRayPoint A 0 σ u).re=A := by simp [exterior_ray_re]
  have hi := exterior_analytic_inverse (exteriorRayPoint A 0 σ u) (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    rw [hline];exact hA))
  have hnorm : c0 ≤ ‖r-1‖ := actual_shifted_radial_lower hA hline
  have him : |(exteriorRayPoint A 0 σ u).im|=u := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
  have he : r.im+Complex.arg (r-1)=(exteriorRayPoint A 0 σ u).im := by
    simpa only [exteriorComplexTortoise,Complex.add_im,Complex.log_im] using congrArg Complex.im hi.2
  have hub : u ≤ ‖r-1‖+Real.pi := by
    calc
      _ = |r.im+Complex.arg (r-1)| := by rw [he,him]
      _ ≤ |r.im|+|Complex.arg (r-1)| := abs_add_le _ _
      _ ≤ ‖r-1‖+Real.pi := add_le_add
        (by simpa only [Complex.sub_im,Complex.one_im,sub_zero] using Complex.abs_im_le_norm (r-1))
        (Complex.abs_arg_le_pi _)
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < c0+Real.pi+1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hub hc0.le,
      mul_le_mul_of_nonneg_right hnorm (show 0 ≤ Real.pi+1 by positivity)]
  · have huR : ‖r‖ ≤ CR*(1+u) := by simpa only [him] using (hgeom _ hline).2
    have ht : ‖r-1‖ ≤ ‖r‖+1 := by simpa only [norm_one] using norm_sub_le r (1:ℂ)
    nlinarith

end RWZ.LowFrequencyBranchFirst.Far
