import RWZ.SpecialFrequencyMiracle
import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Filter
open scoped Topology

/-- Actual canonical RW wave has zero lower-AS Laurent residue. No finite
continued value or equality with a raw value assigned at the pole is claimed. -/
theorem miracle_actual_rw_zero_laurent {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalRWCanonicalHorizon L s X)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
  have h := physical_rw_global_horizon_residue L N hN X
  rw [(miracle_actual_rw_obstruction_zero hL N hN hfreq).2,zero_mul] at h
  exact h

theorem miracle_actual_rw_coefficient_zero_residue {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusCoeff (physicalRWCoeff L) s N)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
  have h := physical_rw_frobenius_residue L N hN
  rw [(miracle_actual_rw_obstruction_zero hL N hN hfreq).1] at h
  exact h

end RWZ
