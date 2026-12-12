import RWZ.ContinuedUPKernel
import RWZ.ExteriorParityStrength

namespace RWZ
open Real Complex Set Filter
open scoped Topology ComplexConjugate

/-- Exact source+delta quotient sign. The only denominator assumptions are
explicit nonzero full Wronskians; no right-basis W is substituted for them. -/
theorem nia_density_quotient_algebra (h hp ur urp ul ulp : ℂ)
    (hr : wronskian h hp ur urp ≠ 0) (hl : wronskian h hp ul ulp ≠ 0) :
    ur/wronskian h hp ur urp-ul/wronskian h hp ul ulp =
      h*wronskian ur urp ul ulp/(wronskian h hp ur urp*wronskian h hp ul ulp) := by
  field_simp
  unfold wronskian
  ring

theorem nia_density_pair_sign (nu q v vp ur urp ul ulp : ℂ)
    (h0 : ur-ul=Complex.I*q*v) (h1 : urp-ulp=Complex.I*q*vp)
    (hW : wronskian v vp ul ulp=2*nu) :
    wronskian ur urp ul ulp=2*Complex.I*nu*q := by
  have he : wronskian ur urp ul ulp=Complex.I*q*wronskian v vp ul ulp := by
    unfold wronskian
    linear_combination ulp*h0-ul*h1
  rw [hW] at he
  exact he.trans (by ring)

end RWZ
