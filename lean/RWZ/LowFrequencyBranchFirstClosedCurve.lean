import RWZ.LowFrequencyBranchFirstClosedPrimitive

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

/-- The actual scaled outer curves lie in RHP beyond an automatic
spatial cutoff, uniformly for BOTH physical banks and every nu>0.
The proof uses the real part of the actual inverse LOG identity. -/
theorem actual_scaled_curve_right (A : ℝ) (hA : 0 < A) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ ν : ℝ, 0 < ν →
      ∀ u : ℝ, U ≤ u → 0 < (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)).re := by
  obtain ⟨c,C,hc,_hC,hgeom⟩ := Far.actual_shifted_radial_comparable A hA
  let U := max 0 (Real.exp (A+1)/c)
  refine ⟨U,le_max_left _ _,?_⟩
  intro σ hσ ν hν u hu
  have hu0 : 0 ≤ u := (le_max_left _ _).trans hu
  have hue : Real.exp (A+1)/c ≤ u := (le_max_right _ _).trans hu
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hi := exterior_analytic_inverse (exteriorRayPoint A 0 σ u) (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))
  have hre : r.re+Real.log ‖r-1‖=A := by
    simpa only [exteriorComplexTortoise,Complex.add_re,Complex.log_re,exterior_ray_re,zero_mul,add_zero] using
      congrArg Complex.re hi.2
  have hlow : Real.exp (A+1) ≤ ‖r-1‖ := by
    have hh := (div_le_iff₀ hc).mp hue
    have hg := (hgeom σ hσ u hu0).1
    change c*(1+u) ≤ ‖r-1‖ at hg
    nlinarith
  have hlog : A+1 ≤ Real.log ‖r-1‖ := by
    have hh := Real.log_le_log (Real.exp_pos (A+1)) hlow
    simpa only [Real.log_exp] using hh
  have hr : r.re ≤ -1 := by linarith
  change 0 < (-(ν:ℂ)*r).re
  norm_num only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,
    zero_mul,sub_zero]
  nlinarith

noncomputable def scaledClosedPrimitive (ell : ℕ) (ν A σ u : ℝ) : ℂ :=
  (-(ν:ℂ))*closedPrimitive ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))

/-- Actual radial chain rule retains w'(u), the frequency s and both
bank orientations in the SAME primitive. No period or finite-part
equality is supplied as a premise. -/
theorem actual_scaled_primitive_derivative (ell : ℕ) {ν A σ u : ℝ} (hA : 0 < A)
    (hw : 0 < (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)).re) :
    HasDerivAt (scaledClosedPrimitive ell ν A σ) (forcingDensity ell ν A σ u) u := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hρ := (low_frequency_amplitude_sheet_rho_derivative _ hZ).const_mul (-(ν:ℂ))
  have hc := ((actual_closed_primitive_derivative ell hw).comp (exteriorRayPoint A 0 σ u) hρ).const_mul (-(ν:ℂ))
  apply (low_frequency_amplitude_vertical_comp_derivative A σ u hc).congr_deriv
  dsimp [forcingDensity]
  ring

end RWZ.LowFrequencyBranchFirst.FreePath
