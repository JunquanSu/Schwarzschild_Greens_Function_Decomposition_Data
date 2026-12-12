import RWZ.OriginASJetNonzero

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Exact physical frequency dictionary nu=i*k at k_AS=-i*gamma.
The initial singular state remains fixed at nu=gamma. -/
theorem origin_as_actual_singular_k_derivative (first : Bool) (L : ℝ) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L (originASGamma L) 0) :
    HasDerivAt (fun k => if first then
      (physicalOriginOrbitPropagator L (I*k) w0 (2*π) (physicalOriginOrbitSingularState L (originASGamma L) w0 0)).2
      else (physicalOriginOrbitPropagator L (I*k) w0 (2*π) (physicalOriginOrbitSingularState L (originASGamma L) w0 0)).1)
      ((-(π:ℂ)*originASGamma L)*
        (if first then (physicalOriginOrbitRegularState L (originASGamma L) w0 0).2
          else (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1)) (-I*originASGamma L) := by
  have he : I*(-I*originASGamma L) = originASGamma L := by
    calc
      _ = -(I^2)*originASGamma L := by ring
      _ = _ := by rw [I_sq]; ring
  have hν := origin_as_actual_singular_derivative first L w0 hw
  rw [←he] at hν
  have hk := hν.comp (-I*originASGamma L)
    ((hasDerivAt_id (-I*originASGamma L)).const_mul I)
  simp only [he,mul_one] at hk
  apply hk.congr_deriv
  calc
    _ = (π:ℂ)*(I^2)*originASGamma L*
      (if first then (physicalOriginOrbitRegularState L (originASGamma L) w0 0).2
        else (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1) := by ring
    _ = _ := by rw [I_sq]; ring

end RWZ
