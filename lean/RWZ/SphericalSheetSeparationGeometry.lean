import RWZ.SphericalSheetSeparationActual

namespace RWZ
open Complex Real Filter
open scoped Topology

theorem spherical_sheet_actual_radial_lower {Z : ℂ} (hZ : 0<Z.re) :
    Z.re/(Z.re+2*(Real.pi+1))*(1+|Z.im|) ≤ ‖exteriorAnalyticRho Z‖ := by
  let r := exteriorAnalyticRho Z
  have hi := exterior_analytic_inverse Z (Or.inl hZ)
  have hr1 : r-1 ≠ 0 := Complex.slitPlane_ne_zero hi.1
  have hre : r.re+Real.log ‖r-1‖=Z.re := by
    simpa only [exterior_tortoise_re] using congrArg Complex.re hi.2
  have him : r.im+Complex.arg (r-1)=Z.im := by
    simpa only [exterior_tortoise_im] using congrArg Complex.im hi.2
  have ht : ‖r-1‖ ≤ ‖r‖+1 := by simpa using norm_sub_le r (1:ℂ)
  have hl := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hr1)
  have ha : Z.re ≤ 2*‖r‖ := by linarith [Complex.re_le_norm r]
  have hb : |Z.im| ≤ ‖r‖+Real.pi := by
    calc
      _ = |r.im+Complex.arg (r-1)| := by rw [him]
      _ ≤ |r.im|+|Complex.arg (r-1)| := abs_add_le _ _
      _ ≤ _ := add_le_add (Complex.abs_im_le_norm r) (Complex.abs_arg_le_pi _)
  have hden : 0 < Z.re+2*(Real.pi+1) := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  change Z.re*(1+|Z.im|) ≤ ‖r‖*(Z.re+2*(Real.pi+1))
  nlinarith [mul_le_mul_of_nonneg_left hb hZ.le,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ Real.pi+1 by positivity)]

/-- Both radial growth bounds are for the SAME actual principal-radial-Log
inverse. They never replace it by a periodic/assigned branch. -/
theorem spherical_sheet_actual_radial_comparable (A : ℝ) (hA : 0<A) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ Z : ℂ, Z.re=A →
      c*(1+|Z.im|) ≤ ‖exteriorAnalyticRho Z‖ ∧
      ‖exteriorAnalyticRho Z‖ ≤ C*(1+|Z.im|) := by
  obtain ⟨R,hR,hlog⟩ := exterior_far_log_threshold
  let C := max R (2*(A+1))
  have hC : 0<C := lt_of_lt_of_le (by linarith : 0<R) (le_max_left _ _)
  refine ⟨A/(A+2*(Real.pi+1)),C,div_pos hA (by positivity),hC,?_⟩
  intro Z hZA
  have hZ : 0<Z.re := hZA.symm ▸ hA
  refine ⟨by simpa [hZA] using spherical_sheet_actual_radial_lower hZ,?_⟩
  let r := exteriorAnalyticRho Z
  by_cases hsmall : ‖r‖ ≤ R
  · exact hsmall.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hC.le (by linarith [abs_nonneg Z.im])))
  · have hbig : R ≤ ‖r‖ := (lt_of_not_ge hsmall).le
    have hr1 : 1 ≤ ‖r-1‖ := by
      have hn := norm_sub_norm_le r (1:ℂ)
      norm_num only [norm_one] at hn
      linarith
    have hu : ‖r-1‖ ≤ 2*‖r‖ := by
      have hn := norm_sub_le r (1:ℂ)
      norm_num only [norm_one] at hn
      linarith
    have hL : ‖Complex.log (r-1)‖ < ‖r‖/8 :=
      (exterior_inverse_log_norm hr1).trans_lt
        ((add_le_add_right (Real.log_le_log (by positivity) hu) _).trans_lt (hlog _ hbig))
    have hi := (exterior_analytic_inverse Z (Or.inl hZ)).2
    change r+Complex.log (r-1)=Z at hi
    have he : r=Z-Complex.log (r-1) := by linear_combination hi
    have hn : ‖r‖ ≤ ‖Z‖+‖Complex.log (r-1)‖ := by
      calc
        _ = ‖Z-Complex.log (r-1)‖ := congrArg norm he
        _ ≤ _ := norm_sub_le _ _
    have hZn : ‖Z‖ ≤ A+|Z.im| := by
      calc
        _ = ‖(Z.re:ℂ)+(Z.im:ℂ)*Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(Z.re:ℂ)‖+‖(Z.im:ℂ)*Complex.I‖ := norm_add_le _ _
        _ = _ := by simp [norm_mul,hZA,abs_of_pos hA]
    have hc2 : 2*(A+1) ≤ C := le_max_right _ _
    nlinarith [abs_nonneg Z.im,mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 1+|Z.im| by positivity)]

end RWZ
