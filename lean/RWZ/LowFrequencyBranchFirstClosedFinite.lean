import RWZ.LowFrequencyBranchFirstClosedCurve

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

/-- The SAME constructed RHP primitive evaluates each actual finite
outer segment. Ordinary integrability and both physical orientations
are derived; no contour exactness hypothesis is used. -/
theorem actual_closed_finite_integral (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ ν : ℝ, 0 < ν →
      ∀ T B : ℝ, U ≤ T → T ≤ B →
        IntervalIntegrable (forcingDensity ell ν A σ) volume T B ∧
        (∫ u in T..B,forcingDensity ell ν A σ u)=
          scaledClosedPrimitive ell ν A σ B-scaledClosedPrimitive ell ν A σ T := by
  obtain ⟨U,hU,hcurve⟩ := actual_scaled_curve_right A hA
  refine ⟨U,hU,?_⟩
  intro σ hσ ν hν T B hUT hTB
  let r := fun u : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  let w := fun u : ℝ => -(ν:ℂ)*r u
  have hr (u : ℝ) : r u≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have hrc : Continuous r := Frequency.actual_ray_rho_continuous hA
  have hw : Continuous w := continuous_const.mul hrc
  have hF : Continuous (fun u : ℝ => lowFrequencyAmplitudeF (r u)) :=
    continuous_const.sub (continuous_const.div hrc hr)
  have hfor : ContinuousOn (fun u : ℝ => SphericalVolterraPrimitive.forcing ell (w u)) (Icc T B) :=
    (actual_closed_forcing_differentiable ell).continuousOn.comp (f:=w) hw.continuousOn
      (fun u hu => hcurve σ hσ ν hν u (hUT.trans hu.1))
  have hcoeff : Continuous (fun u : ℝ => (-(ν:ℂ))*speed σ*lowFrequencyAmplitudeF (r u)) :=
    continuous_const.mul hF
  have hcst : ContinuousOn (fun _u : ℝ => -(ν:ℂ)) (Icc T B) := continuousOn_const
  have hdensity : ContinuousOn (forcingDensity ell ν A σ) (Icc T B) :=
    hcoeff.continuousOn.mul (hcst.mul hfor)
  have hi : IntervalIntegrable (forcingDensity ell ν A σ) volume T B :=
    hdensity.intervalIntegrable_of_Icc hTB
  refine ⟨hi,?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
  intro u hu
  rw [uIcc_of_le hTB] at hu
  exact actual_scaled_primitive_derivative ell hA (hcurve σ hσ ν hν u (hUT.trans hu.1))

end RWZ.LowFrequencyBranchFirst.FreePath
