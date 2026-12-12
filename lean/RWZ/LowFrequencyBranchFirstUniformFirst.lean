import RWZ.LowFrequencyBranchFirstUniformAnchor

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter MeasureTheory
open scoped Topology

private theorem power_ratio_bound (p : ℕ) {t u a b : ℝ}
    (ht : 0≤t) (htu : t≤u) (ha : 0≤a) (hb : 0≤b) :
    (a*(1+t)^p)*(b/(1+u)^p)≤a*b := by
  have hu : 0≤u := ht.trans htu
  calc
    _ ≤ (a*(1+u)^p)*(b/(1+u)^p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) p) ha) (by positivity)
    _ = _ := by rw [mul_assoc,weighted_power_cancel b (1+u) p (by linarith)]

theorem actual_anchored_ray_primitive_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ,0<C ∧ ∀ t u : ℝ,0≤t → t≤u →
      ‖SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ u)-
        SpatialForcing.firstForcingInfinity ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))‖≤C := by
  obtain ⟨CB,CC,hCB,hCC,hanchor⟩ := actual_anchor_ray_growth ell hA hσ
  obtain ⟨D0,D1,D2,hD0,hD1,hD2,hprimitive⟩ := actual_ray_basis_primitive_bounds ell hell hA hσ
  refine ⟨D0+CB*D1+CC*D2,by positivity,fun t u ht htu => ?_⟩
  have hu : 0≤u := ht.trans htu
  let a := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let Z := exteriorRayPoint A 0 σ u
  have hZ : 0<Z.re := by simpa only [Z,exterior_ray_re,zero_mul,add_zero] using hA
  have hb := hanchor t ht
  have hp := hprimitive u hu
  have ht1 : ‖(radialPrimitive (2*ell) a-radialPrimitive (2*ell) 0)*
      (SeedBasis.basisPrimitive ell 2 (-1) 0 Z-SeedBasis.firstInfinity ell)‖≤CB*D1 := by
    rw [norm_mul]
    exact (mul_le_mul hb.1 hp.2.1 (norm_nonneg _) (by positivity)).trans
      (power_ratio_bound (2*ell+1) ht htu hCB.le hD1.le)
  have ht2 : ‖(SpatialForcing.radialLogPrimitive (2*ell) a-SpatialForcing.radialLogPrimitive (2*ell) 0)*
      (SeedBasis.basisPrimitive ell 0 0 (-2) Z-SeedBasis.secondInfinity ell)‖≤CC*D2 := by
    rw [norm_mul]
    exact (mul_le_mul hb.2 hp.2.2 (norm_nonneg _) (by positivity)).trans
      (power_ratio_bound (2*ell+2) ht htu hCC.le hD2.le)
  have he : SpatialForcing.regularForcingPrimitive ell a Z-SpatialForcing.firstForcingInfinity ell a=
      (SpatialForcing.regularForcingPrimitive ell 0 Z-SpatialForcing.firstForcingInfinity ell 0)+
      (radialPrimitive (2*ell) a-radialPrimitive (2*ell) 0)*
        (SeedBasis.basisPrimitive ell 2 (-1) 0 Z-SeedBasis.firstInfinity ell)+
      (SpatialForcing.radialLogPrimitive (2*ell) a-SpatialForcing.radialLogPrimitive (2*ell) 0)*
        (SeedBasis.basisPrimitive ell 0 0 (-2) Z-SeedBasis.secondInfinity ell) := by
    rw [SeedBasis.actual_anchor_primitive_decomposition ell hell a 0 hZ,
      SeedBasis.actual_anchor_infinity_decomposition ell hell a 0]
    ring
  change ‖SpatialForcing.regularForcingPrimitive ell a Z-SpatialForcing.firstForcingInfinity ell a‖≤_
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hp.1 ht1)) ht2)

/-- Uniformity includes EVERY finite start/cutoff pair 0<=t<=T. This
is the regular part of the literal actual finite first-frequency
forcing integral, with no t-dependent hidden constant. -/
theorem actual_finite_first_regular_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ,0<C ∧ ∀ t T : ℝ,0≤t → t≤T →
      ‖(∫ u in t..T,deriv (fun s : ℂ => Near.interaction ell s A σ t u) 0*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ T))+
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))‖≤C := by
  obtain ⟨C,hC,hbound⟩ := actual_anchored_ray_primitive_bound ell hell hA hσ
  refine ⟨2*C,by positivity,fun t T ht htT => ?_⟩
  rw [SpatialForcing.actual_finite_first_forcing_spatial ell hell hA hσ ht htT]
  have he : Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ T))-
      Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))+
      SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ T)-
      SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ t)-Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ T))+
      Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))=
      (SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ T)-
        SpatialForcing.firstForcingInfinity ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))-
      (SpatialForcing.regularForcingPrimitive ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
        (exteriorRayPoint A 0 σ t)-
        SpatialForcing.firstForcingInfinity ell (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hbound t T ht htT) (hbound t t ht le_rfl)).trans_eq (by ring))

end RWZ.LowFrequencyBranchFirst.Uniform
