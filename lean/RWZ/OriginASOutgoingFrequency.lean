import RWZ.OriginASOutgoingOrbit

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The same fixed actual-AS outgoing initial state in physical frequency
k=-i nu. The extra factor i is proved by the chain rule. -/
theorem origin_as_outgoing_actual_k_derivative (first : Bool) (ell : ℕ) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖<physicalOriginFrequencyRadius (multipoleL ell)
      (originASGamma (multipoleL ell)) 0) :
    HasDerivAt (fun k => if first then
      (physicalOriginOrbitPropagator (multipoleL ell) (I*k) w0 (2*π) (originASOutgoingInitialState ell w0)).2
      else (physicalOriginOrbitPropagator (multipoleL ell) (I*k) w0 (2*π) (originASOutgoingInitialState ell w0)).1)
      (((-(π:ℂ)*originASGamma (multipoleL ell))*
        (wronskian (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1
          (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
          (originASOutgoingInitialState ell w0).1 (originASOutgoingInitialState ell w0).2/4))*
        (if first then (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
          else (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1))
      (-I*originASGamma (multipoleL ell)) := by
  have he : I*(-I*originASGamma (multipoleL ell))=originASGamma (multipoleL ell) := by
    calc
      _ = -(I^2)*originASGamma (multipoleL ell) := by ring
      _ = _ := by rw [I_sq]; ring
  have hν := origin_as_outgoing_actual_circuit_derivative first ell w0 hw
  rw [←he] at hν
  have hk := hν.comp (-I*originASGamma (multipoleL ell))
    ((hasDerivAt_id (-I*originASGamma (multipoleL ell))).const_mul I)
  simp only [he,mul_one] at hk
  apply hk.congr_deriv
  calc
    _ = (π:ℂ)*(I^2)*originASGamma (multipoleL ell)*
      (wronskian (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1
        (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
        (originASOutgoingInitialState ell w0).1 (originASOutgoingInitialState ell w0).2/4)*
      (if first then (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).2
        else (physicalOriginOrbitRegularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0).1) := by ring
    _ = _ := by rw [I_sq]; ring

end RWZ
