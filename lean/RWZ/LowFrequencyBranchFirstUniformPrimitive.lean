import RWZ.LowFrequencyBranchFirstUniformCompact

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter
open scoped Topology

/-- Global positive-ray tails of the SAME actual constructed basis
primitives. Both finite compact intervals and the spatial exterior are
included, with constants depending only on the physical fixed ray. -/
theorem actual_ray_basis_primitive_bounds (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D0 D1 D2 : ℝ,0<D0 ∧ 0<D1 ∧ 0<D2 ∧ ∀ u : ℝ,0≤u →
      ‖SpatialForcing.regularForcingPrimitive ell 0 (exteriorRayPoint A 0 σ u)-
        SpatialForcing.firstForcingInfinity ell 0‖≤D0 ∧
      ‖SeedBasis.basisPrimitive ell 2 (-1) 0 (exteriorRayPoint A 0 σ u)-
        SeedBasis.firstInfinity ell‖≤D1/(1+u)^(2*ell+1) ∧
      ‖SeedBasis.basisPrimitive ell 0 0 (-2) (exteriorRayPoint A 0 σ u)-
        SeedBasis.secondInfinity ell‖≤D2/(1+u)^(2*ell+2) := by
  have hc0 : ContinuousOn (SpatialForcing.regularForcingPrimitive ell 0) {Z:ℂ | 0<Z.re} :=
    fun Z hZ => (SpatialForcing.actual_regular_forcing_primitive_derivative ell hell 0 hZ).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (SeedBasis.basisPrimitive ell 2 (-1) 0) {Z:ℂ | 0<Z.re} :=
    fun Z hZ => (SeedBasis.actual_basis_primitive_derivative ell hell 2 (-1) 0 hZ).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (SeedBasis.basisPrimitive ell 0 0 (-2)) {Z:ℂ | 0<Z.re} :=
    fun Z hZ => (SeedBasis.actual_basis_primitive_derivative ell hell 0 0 (-2) hZ).continuousAt.continuousWithinAt
  have hb0 : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖SpatialForcing.regularForcingPrimitive ell 0 Z-SpatialForcing.firstForcingInfinity ell 0‖≤D/‖Z‖^0 := by
    obtain ⟨R,hR,hb⟩ := SeedBasis.actual_base_primitive_uniform_bound ell hell
    exact ⟨R,2,hR,by norm_num,fun Z hZ hnorm => by simpa only [pow_zero,div_one] using hb Z hZ hnorm⟩
  obtain ⟨D0,hD0,hb0⟩ := actual_ray_primitive_decay 0 hc0 hb0 hA hσ
  obtain ⟨D1,hD1,hb1⟩ := actual_ray_primitive_decay (2*ell+1) hc1
    (SeedBasis.actual_first_basis_exterior_bound ell hell) hA hσ
  obtain ⟨D2,hD2,hb2⟩ := actual_ray_primitive_decay (2*ell+2) hc2
    (SeedBasis.actual_second_basis_exterior_bound ell hell) hA hσ
  exact ⟨D0,D1,D2,hD0,hD1,hD2,fun u hu =>
    ⟨by simpa only [pow_zero,div_one] using hb0 u hu,hb1 u hu,hb2 u hu⟩⟩

end RWZ.LowFrequencyBranchFirst.Uniform
