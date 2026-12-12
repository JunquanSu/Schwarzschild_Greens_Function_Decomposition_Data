import RWZ.HorizonRadialCompanionState

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

/-- Both actual ordinary state rows have the exact same horizon winding
factor. The gauge is single-valued; only the specified log lift changes. -/
theorem actual_upper_lower_phase (L : ℝ) (s q : ℂ) :
    value L s upperLog q=horizonFloquetMultiplier s*value L s lowerLog q ∧
    first L s upperLog q=horizonFloquetMultiplier s*first L s lowerLog q := by
  have he : Complex.exp (s*upperLog q)=horizonFloquetMultiplier s*Complex.exp (s*lowerLog q) := by
    have hh : s*upperLog q=2*(Real.pi:ℂ)*Complex.I*s+s*lowerLog q := by
      unfold upperLog lowerLog
      ring
    rw [hh,Complex.exp_add,horizonFloquetMultiplier]
  constructor <;> simp only [value,first,he] <;> ring

theorem actual_lattice_multiplier (N : ℕ) : horizonFloquetMultiplier ((N:ℂ)/2)=(-1:ℂ)^N := by
  unfold horizonFloquetMultiplier
  rw [show 2*(Real.pi:ℂ)*Complex.I*((N:ℂ)/2)=(N:ℂ)*((Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_nat_mul,Complex.exp_pi_mul_I]

theorem actual_lattice_upper_lower_phase (L : ℝ) (N : ℕ) (q : ℂ) :
    value L ((N:ℂ)/2) upperLog q=(-1:ℂ)^N*value L ((N:ℂ)/2) lowerLog q ∧
    first L ((N:ℂ)/2) upperLog q=(-1:ℂ)^N*first L ((N:ℂ)/2) lowerLog q := by
  simpa only [actual_lattice_multiplier] using actual_upper_lower_phase L ((N:ℂ)/2) q

end RWZ.HorizonRadialCompanion
