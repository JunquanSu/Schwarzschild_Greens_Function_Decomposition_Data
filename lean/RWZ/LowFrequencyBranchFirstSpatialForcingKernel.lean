import RWZ.LowFrequencyBranchFirstSpatialForcingPrimitive

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def firstKernel (ell : ℕ) (a Z : ℂ) : ℂ :=
  -(2/(exteriorAnalyticRho Z)^(2*ell))*kernelPrimitive (2*ell) a (exteriorAnalyticRho Z)

/-- The actual finite-kernel frequency derivative is the restriction of
one explicit spatial field, with the inverse tangent 1/(i sigma).
The identity follows from the true finite kernel and FTC; it is not
imposed as boundary matching data. -/
theorem actual_kernel_first_spatial_dictionary (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t≤u) :
    deriv (fun s : ℂ => Frequency.finiteKernel ell s A σ t u) 0=
      firstKernel ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ u)/speed σ := by
  let r := fun a : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a∈exteriorAnalyticDomain := Or.inl (by
    change 0<(exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (a : ℝ) : r a≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hv : speed σ≠0 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hd (a : ℝ) : HasDerivAt (fun b : ℝ => kernelPrimitive (2*ell) (r t) (r b)/speed σ)
      ((radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a) a := by
    have hh := (low_frequency_amplitude_vertical_comp_derivative A σ a
      (actual_kernel_primitive_spatial_derivative ell (r t) (hZ a))).div_const (speed σ)
    apply hh.congr_deriv
    change speed σ*((radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a)/speed σ=_
    exact mul_div_cancel_left₀ _ hv
  have hB : Continuous (fun a : ℝ => radialPrimitive (2*ell) (r a)) :=
    continuous_iff_continuousAt.mpr (fun a =>
      (low_frequency_amplitude_vertical_comp_derivative A σ a
        (actual_primitive_spatial_derivative ell (hZ a))).continuousAt)
  have hrc : Continuous r := Frequency.actual_ray_rho_continuous hA
  have hi : IntervalIntegrable (fun a : ℝ =>
      (radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a) volume t u :=
    ((hB.sub continuous_const).div hrc hr).intervalIntegrable t u
  have he : (∫ a in t..u,(radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a)=
      kernelPrimitive (2*ell) (r t) (r u)/speed σ := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) hi
    simpa only [actual_kernel_primitive_zero,zero_div,sub_zero] using hh
  rw [Frequency.actual_kernel_jet_parts ell hell hA hσ t u htu]
  change -(2/(r u)^(2*ell))*(∫ a in t..u,
    (radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a)=_
  rw [he]
  dsimp [firstKernel,r]
  ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
