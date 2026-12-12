import RWZ.NonASStripIncidenceBoundaryGeometry

namespace RWZ.NonASStripIncidence
open Complex

theorem actual_source_boundary_phase (L : ℝ) (N : ℕ) (r : ℝ) :
    physicalFrobeniusHorizon (physicalRWCoeff L) (nu N) (boundaryPoint r true 0)=
      (-1:ℂ)^N*physicalFrobeniusHorizon (physicalRWCoeff L) (nu N) (boundaryPoint r false 0) ∧
    physicalFrobeniusHorizonState (physicalRWCoeff L) (nu N) (boundaryPoint r true 0)=
      (-1:ℂ)^N*physicalFrobeniusHorizonState (physicalRWCoeff L) (nu N) (boundaryPoint r false 0) := by
  have he : boundaryPoint r true 0=boundaryPoint r false 0+2*(Real.pi:ℂ)*Complex.I := by
    simp only [boundaryPoint,NegativeRadialCharts.sign,Bool.false_eq_true,if_false,if_true,sub_zero,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring
  rw [he,horizon_floquet_wave_phase,horizon_floquet_derivative_phase]
  simp only [nu,HorizonRadialCompanion.actual_lattice_multiplier,and_self]

/-- A nonzero scale on the first column allows collinearity to be tested
without dividing by either unknown solution value. -/
theorem scaled_rows_force_zero_determinant {c d m h f u v : ℂ} (hc : c≠0)
    (hh : c*h=m*(d*u)) (hf : c*f=m*(d*v)) : RWZ.wronskian h f u v=0 := by
  apply (mul_eq_zero.mp (show c*RWZ.wronskian h f u v=0 from ?_)).resolve_left hc
  calc
    _=(c*h)*v-u*(c*f) := by unfold RWZ.wronskian;ring
    _=0 := by rw [hh,hf];ring

end RWZ.NonASStripIncidence
