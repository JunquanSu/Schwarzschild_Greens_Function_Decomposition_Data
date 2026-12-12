import RWZ.NonLatticeCutPoleIncidenceBoundary
namespace RWZ.NonLatticeCutPole.RealRate
open Complex NonASStripIncidence

theorem actual_source_boundary_phase (L β r : ℝ) :
    physicalFrobeniusHorizon (physicalRWCoeff L) (freq β) (boundaryPoint r true 0)=
      horizonFloquetMultiplier (freq β)*physicalFrobeniusHorizon (physicalRWCoeff L) (freq β) (boundaryPoint r false 0) ∧
    physicalFrobeniusHorizonState (physicalRWCoeff L) (freq β) (boundaryPoint r true 0)=
      horizonFloquetMultiplier (freq β)*physicalFrobeniusHorizonState (physicalRWCoeff L) (freq β) (boundaryPoint r false 0) := by
  have he : boundaryPoint r true 0=boundaryPoint r false 0+2*(Real.pi:ℂ)*Complex.I := by
    simp only [boundaryPoint,NegativeRadialCharts.sign,Bool.false_eq_true,if_false,if_true,sub_zero,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring
  rw [he,horizon_floquet_wave_phase,horizon_floquet_derivative_phase]
  exact ⟨rfl,rfl⟩
end RWZ.NonLatticeCutPole.RealRate
