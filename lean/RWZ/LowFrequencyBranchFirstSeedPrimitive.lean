import RWZ.LowFrequencyBranchFirstSeedBasis

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

theorem actual_basis_primitive_one (ell : ℕ) (b c d : ℂ) : basisPrimitive ell b c d 1=0 := by
  simp only [basisPrimitive,strengthContourPrimitive,sub_self,zero_mul,MeasureTheory.integral_zero]

/-- The finite primitive has the SAME finite anchor dependence as its
actual density. Equality follows from actual derivatives and the common
unit anchor, not from a desired contour identity. -/
theorem actual_anchor_primitive_decomposition (ell : ℕ) (hell : 2≤ell)
    (a a0 : ℂ) {Z : ℂ} (hZ : 0<Z.re) :
    SpatialForcing.regularForcingPrimitive ell a Z=
      SpatialForcing.regularForcingPrimitive ell a0 Z+
      (radialPrimitive (2*ell) a-radialPrimitive (2*ell) a0)*basisPrimitive ell 2 (-1) 0 Z+
      (SpatialForcing.radialLogPrimitive (2*ell) a-
        SpatialForcing.radialLogPrimitive (2*ell) a0)*basisPrimitive ell 0 0 (-2) Z := by
  let S : Set ℂ := {W:ℂ | 0<W.re}
  let b := radialPrimitive (2*ell) a-radialPrimitive (2*ell) a0
  let c := SpatialForcing.radialLogPrimitive (2*ell) a-SpatialForcing.radialLogPrimitive (2*ell) a0
  let G := fun W : ℂ => SpatialForcing.regularForcingPrimitive ell a W-
    (SpatialForcing.regularForcingPrimitive ell a0 W+
      b*basisPrimitive ell 2 (-1) 0 W+c*basisPrimitive ell 0 0 (-2) W)
  have hd (W : ℂ) (hW : W∈S) : HasDerivAt G 0 W := by
    have hp := (SpatialForcing.actual_regular_forcing_primitive_derivative ell hell a hW).sub
      (((SpatialForcing.actual_regular_forcing_primitive_derivative ell hell a0 hW).add
        ((actual_basis_primitive_derivative ell hell 2 (-1) 0 hW).const_mul b)).add
          ((actual_basis_primitive_derivative ell hell 0 0 (-2) hW).const_mul c))
    apply hp.congr_deriv
    have he := actual_anchor_decomposition ell a a0 W
    change SpatialForcing.regularForcing ell a W-
      (SpatialForcing.regularForcing ell a0 W+b*firstBasis ell W+c*secondBasis ell W)=0
    dsimp only [b,c]
    rw [he]
    ring
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨K,hK⟩ := hS.exists_is_const_of_deriv_eq_zero
    ((convex_halfSpace_re_gt (0:ℝ)).isPreconnected)
    (fun W hW => (hd W hW).differentiableAt.differentiableWithinAt)
    (fun W hW => (hd W hW).deriv)
  have hK0 := hK 1 (by change 0<(1:ℂ).re;norm_num)
  have hz : G 1=0 := by
    simp only [G,SpatialForcing.regularForcingPrimitive,strengthContourPrimitive,
      sub_self,zero_mul,MeasureTheory.integral_zero,actual_basis_primitive_one,mul_zero,add_zero]
  rw [hz] at hK0
  have hh := hK Z hZ
  rw [←hK0] at hh
  dsimp only [G,b,c] at hh
  exact sub_eq_zero.mp hh

end RWZ.LowFrequencyBranchFirst.SeedBasis
