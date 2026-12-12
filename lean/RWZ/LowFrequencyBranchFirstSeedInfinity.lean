import RWZ.LowFrequencyBranchFirstSeedPowerCircle

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

noncomputable def firstInfinity (ell : ℕ) : ℂ := powerInfinity (basisPrimitive ell 2 (-1) 0)
noncomputable def secondInfinity (ell : ℕ) : ℂ := powerInfinity (basisPrimitive ell 0 0 (-2))

theorem actual_first_basis_real_limit (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun x : ℝ => basisPrimitive ell 2 (-1) 0 (x:ℂ)) atTop (𝓝 (firstInfinity ell)) := by
  obtain ⟨R,C,hR,hC,hb⟩ := actual_first_basis_coordinate_bound ell hell
  exact power_real_limit (2*ell) (actual_basis_analytic ell hell 2 (-1) 0)
    (fun _ hZ => actual_basis_primitive_derivative ell hell 2 (-1) 0 hZ) (by linarith) hC.le hb

theorem actual_second_basis_real_limit (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun x : ℝ => basisPrimitive ell 0 0 (-2) (x:ℂ)) atTop (𝓝 (secondInfinity ell)) := by
  obtain ⟨R,C,hR,hC,hb⟩ := actual_second_basis_coordinate_bound ell hell
  exact power_real_limit (2*ell+1) (actual_basis_analytic ell hell 0 0 (-2))
    (fun _ hZ => actual_basis_primitive_derivative ell hell 0 0 (-2) hZ) (by linarith) hC.le hb

theorem actual_first_basis_exterior_bound (ell : ℕ) (hell : 2≤ell) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖basisPrimitive ell 2 (-1) 0 Z-firstInfinity ell‖≤C/‖Z‖^(2*ell+1) := by
  obtain ⟨R,C,hR,hC,hb⟩ := actual_first_basis_coordinate_bound ell hell
  refine ⟨2*R,2*C*2^(2*ell+2)+C,by linarith,by positivity,fun Z hZ hnorm => ?_⟩
  exact power_primitive_exterior_bound (2*ell) (actual_basis_analytic ell hell 2 (-1) 0)
    (fun _ hZ => actual_basis_primitive_derivative ell hell 2 (-1) 0 hZ) (by linarith) hC.le hb hZ hnorm

theorem actual_second_basis_exterior_bound (ell : ℕ) (hell : 2≤ell) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖basisPrimitive ell 0 0 (-2) Z-secondInfinity ell‖≤C/‖Z‖^(2*ell+2) := by
  obtain ⟨R,C,hR,hC,hb⟩ := actual_second_basis_coordinate_bound ell hell
  refine ⟨2*R,2*C*2^(2*ell+3)+C,by linarith,by positivity,fun Z hZ hnorm => ?_⟩
  exact power_primitive_exterior_bound (2*ell+1) (actual_basis_analytic ell hell 0 0 (-2))
    (fun _ hZ => actual_basis_primitive_derivative ell hell 0 0 (-2) hZ) (by linarith) hC.le hb hZ hnorm

/-- The anchor-dependent infinity constant is an actual finite affine
combination of constructed basis limits. No analytic dependence of an
assigned bank constant is assumed. -/
theorem actual_anchor_infinity_decomposition (ell : ℕ) (hell : 2≤ell) (a a0 : ℂ) :
    SpatialForcing.firstForcingInfinity ell a=SpatialForcing.firstForcingInfinity ell a0+
      (radialPrimitive (2*ell) a-radialPrimitive (2*ell) a0)*firstInfinity ell+
      (SpatialForcing.radialLogPrimitive (2*ell) a-
        SpatialForcing.radialLogPrimitive (2*ell) a0)*secondInfinity ell := by
  have h := ((SpatialForcing.actual_regular_primitive_real_limit ell hell a0).add
    ((actual_first_basis_real_limit ell hell).const_mul
      (radialPrimitive (2*ell) a-radialPrimitive (2*ell) a0))).add
    ((actual_second_basis_real_limit ell hell).const_mul
      (SpatialForcing.radialLogPrimitive (2*ell) a-SpatialForcing.radialLogPrimitive (2*ell) a0))
  have hh : Tendsto (fun x : ℝ => SpatialForcing.regularForcingPrimitive ell a (x:ℂ)) atTop
      (𝓝 (SpatialForcing.firstForcingInfinity ell a0+
        (radialPrimitive (2*ell) a-radialPrimitive (2*ell) a0)*firstInfinity ell+
        (SpatialForcing.radialLogPrimitive (2*ell) a-
          SpatialForcing.radialLogPrimitive (2*ell) a0)*secondInfinity ell)) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (actual_anchor_primitive_decomposition ell hell a a0 hx).symm
  exact tendsto_nhds_unique (SpatialForcing.actual_regular_primitive_real_limit ell hell a) hh

end RWZ.LowFrequencyBranchFirst.SeedBasis
