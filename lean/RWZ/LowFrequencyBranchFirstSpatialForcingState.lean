import RWZ.LowFrequencyBranchFirstSpatialForcingKernel

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter MeasureTheory ExteriorJost
open scoped Topology

noncomputable def zeroKernel (ell : ℕ) (a Z : ℂ) : ℂ :=
  (radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) a)/
    (exteriorAnalyticRho Z)^(2*ell)

noncomputable def residualFirst (ell : ℕ) (Z : ℂ) : ℂ :=
  ((2*ell+1:ℕ):ℂ)*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^2

/-- One actual spatial first-forcing field, weighted by the SAME
canonical zero profile. Its restriction theorem derives the full
frequency product rule rather than assuming a physical first jet. -/
noncomputable def firstForcing (ell : ℕ) (a Z : ℂ) : ℂ :=
  (firstKernel ell a Z*lowFrequencyAmplitudeSheetPerturbation ell 0 Z+
    zeroKernel ell a Z*residualFirst ell Z)*Forcing.commonZeroRatio ell Z

theorem actual_zero_kernel_spatial_dictionary (ell : ℕ) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t≤u) :
    Frequency.finiteKernel ell 0 A σ t u=
      zeroKernel ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ u)/speed σ := by
  have he := Frequency.actual_finite_kernel_dictionary ell 0 A σ t u htu
  simp only [Complex.ofReal_zero,neg_zero] at he
  rw [he,actual_zero_kernel ell hA hσ t u htu]
  dsimp [zeroKernel]
  ring

/-- BOTH terms of the true finite-kernel frequency product rule have
the common spatial representation. The actual ray tangent multiplies
the spatial density, and the ordinary zero state is not replaced by1. -/
theorem actual_first_forcing_spatial_dictionary (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t≤u) (hu : 0≤u) :
    deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u=
        speed σ*firstForcing ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
          (exteriorRayPoint A 0 σ u) := by
  have hZ : exteriorRayPoint A 0 σ u∈exteriorAnalyticDomain := Or.inl (by
    change 0<(exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hK := Frequency.actual_finite_kernel_derivative ell (σ:=σ) hA t u htu
  have hR := (low_frequency_amplitude_actual_sheet_residual_first_jet ell (by omega) _ hZ).const_mul ((speed σ)^2)
  have hd := (hK.mul hR).deriv
  change deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0=_ at hd
  rw [hd,←hK.deriv,
    actual_kernel_first_spatial_dictionary ell hell hA hσ t u htu,
    actual_zero_kernel_spatial_dictionary ell hA hσ t u htu,
    Forcing.actual_zero_ratio_common_field ell hell hA hσ hu]
  have hv : speed σ≠0 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hS1 : ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^2)=residualFirst ell (exteriorRayPoint A 0 σ u) := by
    simp only [residualFirst,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [hS1]
  dsimp only [firstForcing]
  generalize hvc : speed σ=v
  have hvn : v≠0 := by rw [←hvc];exact hv
  field_simp [hvn]
  ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
