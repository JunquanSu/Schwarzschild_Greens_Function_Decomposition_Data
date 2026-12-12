import RWZ.LowFrequencyBranchFirstFarFinite

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

theorem free_ray_kernel_continuous (ell : ℕ) {s : ℂ} (hs : s ≠ 0) {A σ : ℝ} (hA : 0 < A)
    (hp : ∀ a : ℝ,(lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)) ≠ 0) (t : ℝ) :
    Continuous (freeRayKernel ell s A σ t) := by
  let f := fun a : ℝ => SphericalVolterraPrimitive.freeMode ell
    (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))
  let r := fun a : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (a : ℝ) : r a ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hf (a : ℝ) : f a ≠ 0 := actual_free_mode_nonzero ell hs (hZ a) (hp a)
  have hfc : Continuous f := free_mode_ray_continuous ell hs hA
  have hrc : Continuous r := Frequency.actual_ray_rho_continuous hA
  have hF : Continuous (fun a : ℝ => lowFrequencyAmplitudeF (r a)) :=
    continuous_const.sub (continuous_const.div hrc hr)
  let g := fun a : ℝ => lowFrequencyAmplitudeF (r a)/(f a)^2
  have hg : Continuous g := hF.div (hfc.pow 2) (fun a => pow_ne_zero _ (hf a))
  have hI : Continuous (fun u : ℝ => ∫ a in t..u,g a) :=
    continuous_primitive (fun a b => hg.intervalIntegrable a b) t
  have he (u : ℝ) : freeRayKernel ell s A σ t u=(f u)^2*(∫ a in t..u,g a) := by
    unfold freeRayKernel
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a _
    change (f u/f a)^2*lowFrequencyAmplitudeF (r a)=(f u)^2*g a
    dsimp [g]
    simp only [div_pow,div_eq_mul_inv]
    ring
  exact ((hfc.pow 2).mul hI).congr (fun u => (he u).symm)

theorem actual_kernel_error_row_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ,
      Continuous (fun u : ℝ => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-
        freeRayKernel ell (-(ν:ℂ)) A σ t u) := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A,
    low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ] with ν hν hp hc
  intro t
  have hs : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν))
  have hroot (a : ℝ) := hp (exteriorRayPoint A 0 σ a) (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)) (by simp [exterior_ray_re])
  exact (hc t).sub (free_ray_kernel_continuous ell hs hA hroot t)

end RWZ.LowFrequencyBranchFirst.Far
