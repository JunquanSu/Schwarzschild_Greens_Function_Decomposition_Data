import RWZ.LowFrequencyBranchFirstFarApprox

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

/-- Global off-origin FREE algebra, with its natural polynomial guard.
No second Schwarz solution is asserted. -/
theorem closed_kernel_primitive (ell : ℕ) {w : ℂ} (hw : w≠0)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval w≠0) :
    SphericalVolterraPrimitive.kernel ell w=(SphericalVolterraPrimitive.freeMode ell w)^2*
      (SphericalVolterraPrimitive.quotient ell w/SphericalVolterraPrimitive.C ell) := by
  have hm : SphericalVolterraPrimitive.m ell w≠0 := mul_ne_zero (Complex.exp_ne_zero _) hp
  rw [SphericalVolterraPrimitive.kernel_off_zero ell hw,SphericalVolterraPrimitive.raw_kernel_mn]
  unfold SphericalVolterraPrimitive.freeMode SphericalVolterraPrimitive.quotient
  field_simp [hw,hm,SphericalVolterraPrimitive.constant_nonzero ell]
  ring

/-- Exact primitive on the ACTUAL radial curve. The tangent is s*i*sigma,
not s alone. Both the exterior inverse and free polynomial guards refer
to the same sheet as the physical far comparison. -/
theorem actual_free_primitive_derivative (ell : ℕ) {s : ℂ} {A σ : ℝ}
    (hA : 0 < A) (u : ℝ)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))≠0) :
    HasDerivAt (fun a : ℝ => SphericalVolterraPrimitive.quotient ell
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))/SphericalVolterraPrimitive.C ell)
      ((s*speed σ)*(lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*
        SphericalVolterraPrimitive.inverseFreeSquare ell
          (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))) u := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hm : SphericalVolterraPrimitive.m ell
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))≠0 := mul_ne_zero (Complex.exp_ne_zero _) hp
  have hρ := (low_frequency_amplitude_sheet_rho_derivative _ hZ).const_mul s
  have hd := (SphericalVolterraPrimitive.quotient_primitive_derivative ell hm).comp (exteriorRayPoint A 0 σ u) hρ
  have hray := low_frequency_amplitude_vertical_comp_derivative A σ u hd
  convert hray using 1
  ring

theorem actual_free_primitive_integral (ell : ℕ) {s : ℂ} (hs : s≠0) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1)
    (hp : ∀ a : ℝ,(lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))≠0) (t u : ℝ) :
    Far.freeRayKernel ell s A σ t u=
      (SphericalVolterraPrimitive.freeMode ell
        (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))^2*
      ((SphericalVolterraPrimitive.quotient ell
        (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/SphericalVolterraPrimitive.C ell-
        SphericalVolterraPrimitive.quotient ell
        (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t))/SphericalVolterraPrimitive.C ell)/(s*speed σ)) := by
  let r := fun a : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  let f := fun a : ℝ => SphericalVolterraPrimitive.freeMode ell (s*r a)
  let g := fun a : ℝ => lowFrequencyAmplitudeF (r a)/(f a)^2
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (a : ℝ) : r a≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hf (a : ℝ) : f a≠0 := Far.actual_free_mode_nonzero ell hs (hZ a) (hp a)
  have hfc : Continuous f := Far.free_mode_ray_continuous ell hs hA
  have hrc : Continuous r := Frequency.actual_ray_rho_continuous hA
  have hF : Continuous (fun a : ℝ => lowFrequencyAmplitudeF (r a)) :=
    continuous_const.sub (continuous_const.div hrc hr)
  have hg : Continuous g := hF.div (hfc.pow 2) (fun a => pow_ne_zero _ (hf a))
  have hd (a : ℝ) : HasDerivAt (fun a : ℝ => SphericalVolterraPrimitive.quotient ell (s*r a)/
      SphericalVolterraPrimitive.C ell) ((s*speed σ)*g a) a := by
    have hh := actual_free_primitive_derivative ell hA a (hp a)
    apply hh.congr_deriv
    rw [SphericalVolterraPrimitive.inverse_free_square_eq]
    change (s*speed σ)*(lowFrequencyAmplitudeF (r a)*(f a)^(-2:ℤ))=(s*speed σ)*g a
    dsimp [g]
    simp only [zpow_neg,zpow_ofNat,div_eq_mul_inv]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hd a) ((continuous_const.mul hg).intervalIntegrable t u)
  rw [intervalIntegral.integral_const_mul] at hi
  have hspeed : speed σ≠0 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hgi : (∫ a in t..u,g a)=
      (SphericalVolterraPrimitive.quotient ell (s*r u)/SphericalVolterraPrimitive.C ell-
        SphericalVolterraPrimitive.quotient ell (s*r t)/SphericalVolterraPrimitive.C ell)/(s*speed σ) := by
    apply (eq_div_iff (mul_ne_zero hs hspeed)).mpr
    simpa only [mul_comm] using hi
  have he : Far.freeRayKernel ell s A σ t u=(f u)^2*(∫ a in t..u,g a) := by
    unfold Far.freeRayKernel
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a _ha
    change (f u/f a)^2*lowFrequencyAmplitudeF (r a)=(f u)^2*g a
    dsimp [g]
    simp only [div_pow,div_eq_mul_inv]
    ring
  rw [he,hgi]

end RWZ.LowFrequencyBranchFirst.FreePath
