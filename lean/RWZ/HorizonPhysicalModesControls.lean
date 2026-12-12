import RWZ.HorizonPhysicalModes
import RWZ.PhysicalMass

namespace RWZ
open Real Filter Finset
open scoped Topology

/-- Exact two-term harmonic readout, independent finite rational arithmetic. -/
theorem horizon_modes_control_two_terms (p : Parity) :
    horizonModeHarmonic p 0+horizonModeHarmonic p 1 = -horizonModeKappa p/2 := by
  norm_num [horizonModeHarmonic]
  ring

theorem horizon_modes_control_first_signs :
    horizonModeHarmonic .axial 0 = -(1/(2*π):ℂ) ∧
    horizonModeHarmonic .polar 0 = (1/(2*π):ℂ) := by
  norm_num [horizonModeHarmonic,horizonModeKappa]

theorem horizon_modes_control_wrong_parity :
    horizonModeKappa .polar ≠ horizonModeKappa .axial := by
  intro h
  change -(1/(2*π):ℂ) = (1/(2*π):ℂ) at h
  have hre : -(1/(2*π):ℝ) = (1/(2*π):ℝ) := by exact_mod_cast h
  have hp : (0:ℝ) < 1/(2*π) := by positivity
  linarith

/-- A single AS-index replacement is an absolutely summable finite correction.
This states no physical detour formula and excludes zero frequency. -/
theorem horizon_modes_control_finite_exception (N : ℕ) (a : ℂ) :
    Summable (fun n : ℕ => if n+1 = N then a else 0) := by
  apply summable_of_ne_finset_zero (s := {N-1})
  intro n hn
  simp only [mem_singleton] at hn
  have hne : n+1 ≠ N := by omega
  simp only [hne,if_false]

/-- Actual ell=2 modes: upper T=2 is inside, upper T=4 outside, for
X=-1,Y=-2. This detects interchanging the upper and lower time signs. -/
theorem horizon_modes_control_upper_threshold (p : Parity) :
    Summable (fun n => ‖horizonPhysicalMode p 2 (n+1) (-1) (-2) 1 2‖) ∧
    ¬ Tendsto (fun n => horizonPhysicalMode p 2 (n+1) (-1) (-2) 1 4) atTop (𝓝 0) := by
  exact ⟨horizon_physical_upper_strict p 2 (by norm_num) (-1) (-2) 2 (by norm_num),
    (horizon_physical_upper_exterior p 2 (by norm_num) (-1) (-2) 4 (by norm_num)).1⟩

theorem horizon_modes_control_lower_threshold (p : Parity) :
    Summable (fun n => ‖horizonPhysicalMode p 2 (n+1) (-1) (-2) (-1) (-2)‖) ∧
    ¬ Tendsto (fun n => horizonPhysicalMode p 2 (n+1) (-1) (-2) (-1) (-4)) atTop (𝓝 0) := by
  exact ⟨horizon_physical_lower_strict p 2 (by norm_num) (-1) (-2) (-2) (by norm_num),
    (horizon_physical_lower_exterior p 2 (by norm_num) (-1) (-2) (-4) (by norm_num)).1⟩

theorem horizon_modes_control_actual_endpoint (p : Parity) :
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p 2 (j+1) (-1) (-2) 1 3) atTop (𝓝 l)) ∧
    ¬ Summable (fun n => ‖horizonPhysicalMode p 2 (n+1) (-1) (-2) 1 3‖) := by
  have he : -((-1:ℝ)+(-2)) = 3 := by norm_num
  simpa only [he] using (horizon_physical_upper_endpoint p 2 (by norm_num) (-1) (-2)).2

/-- Exact clockwise/counterclockwise cancellation of the printed i/N.
Reversing only one factor gives the opposite sign and is rejected. -/
theorem horizon_modes_control_orientation :
    (-Complex.I)*(Complex.I/2) = (1/2:ℂ) ∧
    Complex.I*(Complex.I/2) ≠ (1/2:ℂ) := by
  constructor
  · calc
      _ = ((-Complex.I)*Complex.I)/2 := by ring
      _ = _ := by simp
  · have h : Complex.I*(Complex.I/2) = -(1/2:ℂ) := by
      calc
        _ = (Complex.I*Complex.I)/2 := by ring
        _ = _ := by simp <;> ring
    rw [h]
    norm_num

/-- At ell=2,N=1 the old Neumann mass hypothesis is false for BOTH parities.
Nevertheless the actual canonical radial has both unit boundary rows. -/
theorem horizon_modes_control_canonical_low_index (p : Parity) :
    (¬ potentialMass (physicalPotential p 2) < (1:ℝ)/2) ∧
    Tendsto (fun X => horizonModeRadial p 2 1 X/Complex.exp ((1:ℂ)/2*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (horizonModeRadial p 2 1) X/
      ((1:ℂ)/2*Complex.exp ((1:ℂ)/2*(X:ℂ)))) atBot (𝓝 1) := by
  constructor
  · rw [physical_potential_mass p 2 (by norm_num)]
    norm_num [multipoleL]
  · simpa only [Nat.cast_one] using
      horizon_mode_radial_unit_state p 2 (by norm_num) 1 (by norm_num)

/-- An actual N=1 residue at X=+1 is covered with no mass or left-point
premise. This point and index were outside the old consumer's guarantees. -/
theorem horizon_modes_control_canonical_global_residue (p : Parity) :
    Tendsto (fun s : ℂ => (s+(1:ℂ)/2)*horizonModeFrobenius p 2 s 1)
      (𝓝[≠] (-(1:ℂ)/2))
      (𝓝 (horizonModeCoefficient p 2 1*horizonModeRadial p 2 1 1)) := by
  simpa only [Nat.cast_one] using
    horizon_physical_mode_radial_residue p 2 (by norm_num) 1 (by norm_num) 1

/-- All-N also includes the finite AS index, but a zero residue is not
silently promoted to a genuine pole or a full Green detour identity. -/
theorem horizon_modes_control_canonical_as_radial (p : Parity) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(8:ℂ)/2)*horizonModeFrobenius p 2 s X)
      (𝓝[≠] (-(8:ℂ)/2))
      (𝓝 (horizonModeCoefficient p 2 8*horizonModeRadial p 2 8 X)) :=
  horizon_physical_mode_radial_residue p 2 (by norm_num) 8 (by norm_num) X

/-- The polar constructor's physical domain check must not be discarded. -/
theorem horizon_modes_control_wrong_polar_domain :
    ¬ 2 ≤ (multipoleL 1-2)/2 := by norm_num [multipoleL]

end RWZ
