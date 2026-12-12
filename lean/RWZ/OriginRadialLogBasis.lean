import RWZ.OriginRadialLogBranches
import RWZ.Algebra

namespace RWZ.OriginRadialLog
open Set Filter Complex
open scoped Topology

noncomputable def basisValue (L : ℝ) (ν : ℂ) (T : ℂ→ℂ) (r : ℂ) : ℂ :=
  originRegularPhysical L ν r*T r

noncomputable def basisFirst (L : ℝ) (ν : ℂ) (T : ℂ→ℂ) (r : ℂ) : ℂ :=
  originRegularXState L ν r*T r+(originRegularPhysical L ν r)⁻¹

theorem actual_reduction_density (L : ℝ) (ν : ℂ) {r : ℂ} (h0 : r≠0) (h1 : r-1≠0)
    (ha : originRegularSum L ν r≠0) :
    regularizer L ν r/r^5=(r/(r-1))/(originRegularPhysical L ν r)^2 := by
  unfold regularizer denominator originRegularPhysical
  field_simp (disch := simp [h0,h1,ha]) [h0,h1,ha]
  ring

theorem basis_value_hasDeriv (L : ℝ) (ν : ℂ) {T : ℂ→ℂ} {r : ℂ}
    (hs : originCoefficientScale L ν*‖r‖<1) (h0 : r≠0) (h1 : r-1≠0)
    (ha : originRegularSum L ν r≠0) (hT : HasDerivAt T (regularizer L ν r/r^5) r) :
    HasDerivAt (basisValue L ν T) ((r/(r-1))*basisFirst L ν T r) r := by
  have hR := regular_value_nonzero L ν h0 ha
  have ht := hT.congr_deriv (actual_reduction_density L ν h0 h1 ha)
  have hd := (regular_value_hasDeriv L ν hs h0 h1).mul ht
  apply hd.congr_deriv
  unfold basisFirst
  field_simp (disch := simp [h0,h1,hR]) [h0,h1,hR]
  ring

theorem basis_first_hasDeriv (L : ℝ) (ν : ℂ) {T : ℂ→ℂ} {r : ℂ}
    (hs : originCoefficientScale L ν*‖r‖<1) (h0 : r≠0) (h1 : r-1≠0)
    (ha : originRegularSum L ν r≠0) (hT : HasDerivAt T (regularizer L ν r/r^5) r) :
    HasDerivAt (basisFirst L ν T)
      ((r/(r-1))*(ν^2+complexRWPotential L r)*basisValue L ν T r) r := by
  have hR := regular_value_nonzero L ν h0 ha
  have ht := hT.congr_deriv (actual_reduction_density L ν h0 h1 ha)
  have hd := ((regular_first_hasDeriv L ν hs h0 h1).mul ht).add
    ((regular_value_hasDeriv L ν hs h0 h1).inv hR)
  apply hd.congr_deriv
  unfold basisValue
  field_simp (disch := simp [h0,h1,hR]) [h0,h1,hR]
  ring

theorem actual_ordered_wronskian (L : ℝ) (ν : ℂ) (T : ℂ→ℂ) {r : ℂ}
    (h0 : r≠0) (ha : originRegularSum L ν r≠0) :
    RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r)
      (basisValue L ν T r) (basisFirst L ν T r)=1 := by
  have hR := regular_value_nonzero L ν h0 ha
  unfold RWZ.wronskian basisValue basisFirst
  field_simp [hR]
  ring

theorem actual_value_jump (L : ℝ) (ν r : ℂ) :
    basisValue L ν (lowerPrimitive L ν) r-basisValue L ν (upperPrimitive L ν) r=
      ((2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer L ν) 4)*originRegularPhysical L ν r := by
  unfold basisValue
  linear_combination originRegularPhysical L ν r*(actual_primitive_jump L ν r)

theorem actual_first_jump (L : ℝ) (ν r : ℂ) :
    basisFirst L ν (lowerPrimitive L ν) r-basisFirst L ν (upperPrimitive L ν) r=
      ((2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer L ν) 4)*originRegularXState L ν r := by
  unfold basisFirst
  linear_combination originRegularXState L ν r*(actual_primitive_jump L ν r)

end RWZ.OriginRadialLog
