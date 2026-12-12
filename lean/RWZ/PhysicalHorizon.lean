import RWZ.HorizonJost
import RWZ.HorizonUniqueness
import RWZ.HorizonFluxControl
import RWZ.HorizonODEUniqueness

namespace RWZ
open Real MeasureTheory Filter
open scoped Topology

inductive Parity where
  | axial
  | polar

noncomputable def multipoleL (ell : ℕ) : ℝ := (ell:ℝ)*((ell:ℝ)+1)
noncomputable def physicalPotential (p : Parity) (ell : ℕ) : ℝ → ℝ :=
  match p with
  | .axial => physicalRW (multipoleL ell)
  | .polar => physicalZerilli ((multipoleL ell-2)/2)

theorem multipole_L_bound (ell : ℕ) (hell : 2 ≤ ell) : 6 ≤ multipoleL ell := by
  have h : (2:ℝ) ≤ (ell:ℝ) := Nat.cast_le.mpr hell
  unfold multipoleL
  nlinarith [sq_nonneg ((ell:ℝ)-2)]

theorem physical_potential_properties (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Continuous (physicalPotential p ell) ∧ Integrable (physicalPotential p ell) ∧
      ∀ X, 0 < physicalPotential p ell X := by
  have hL := multipole_L_bound ell hell
  have hlam : 2 ≤ (multipoleL ell-2)/2 := by linarith
  cases p with
  | axial => exact ⟨physical_rw_continuous _,physical_rw_integrable hL,physical_rw_positive hL⟩
  | polar => exact ⟨physical_zerilli_continuous hlam,physical_zerilli_integrable hlam,
      fun X => zerilli_positive hlam (exterior_z_mem X).1 (exterior_z_mem X).2⟩

/-- Both physical Schwarzschild parity potentials: a constructed classical
horizon radial solution at k=i nu/2, unit horizon normalization, and a proved
relative high-frequency bound. Complex-frequency family identification and
resonant residue continuation remain separate formal obligations. -/
theorem physical_positive_horizon (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (ν : ℝ) (hν : 0 < ν) (hlarge : 2*potentialMass (physicalPotential p ell) ≤ ν) :
    (∀ X, HasDerivAt (deriv (horizonIN (physicalPotential p ell) ν))
      ((ν^2/4+physicalPotential p ell X)*horizonIN (physicalPotential p ell) ν X) X) ∧
    Tendsto (fun X => horizonIN (physicalPotential p ell) ν X/exp (ν*X/2)) atBot (𝓝 1) ∧
    ∀ X, |horizonIN (physicalPotential p ell) ν X/exp (ν*X/2)-1| ≤
      2*potentialMass (physicalPotential p ell)/ν := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  have hnon : ∀ u, 0 ≤ physicalPotential p ell u := fun u => (hp u).le
  have hQ : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg (fun u => abs_nonneg _)
  have hs : potentialMass (physicalPotential p ell) < ν := by linarith
  exact ⟨fun X => horizon_in_second_derivative hν hi hnon hs hc X,
    horizon_in_unit_boundary hν hi hnon hs,
    fun X => horizon_in_relative_error hν hi hnon hlarge X⟩

/-- Full positive-axis state, including the independently proved derivative
normalization and relative high-frequency estimate. -/
theorem physical_positive_horizon_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (ν : ℝ) (hν : 0 < ν) (hlarge : 2*potentialMass (physicalPotential p ell) ≤ ν) :
    Tendsto (fun X => deriv (horizonIN (physicalPotential p ell) ν) X/
      ((ν/2)*exp (ν*X/2))) atBot (𝓝 1) ∧
    ∀ X, |deriv (horizonIN (physicalPotential p ell) ν) X/
      ((ν/2)*exp (ν*X/2))-1| ≤ 6*potentialMass (physicalPotential p ell)/ν := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  have hnon : ∀ u, 0 ≤ physicalPotential p ell u := fun u => (hp u).le
  have hQ : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg (fun u => abs_nonneg _)
  have hs : potentialMass (physicalPotential p ell) < ν := by linarith
  exact ⟨horizon_in_derivative_unit_boundary hν hi hnon hs hc,
    fun X => horizon_in_derivative_relative_error hν hi hnon hlarge hc X⟩

/-- Identification with the unique classical physical horizon boundary
problem on the positive imaginary axis. No WKB or remainder bound on f
is assumed. Complex-frequency family/residue identification remains open. -/
theorem physical_positive_horizon_unique (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (ν : ℝ) (hν : 0 < ν) (hsmall : potentialMass (physicalPotential p ell) < ν)
    {f : ℝ → ℝ} (hfd : ∀ X, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X, HasDerivAt (deriv f)
      ((ν^2/4+physicalPotential p ell X)*f X) X)
    (hfunit : Tendsto (fun X => f X/exp (ν*X/2)) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/((ν/2)*exp (ν*X/2))) atBot (𝓝 1)) :
    f = horizonIN (physicalPotential p ell) ν := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  exact horizon_in_ode_unique hν hi (fun u => (hp u).le) hsmall hc hfd hfdd hfunit hfpunit
end RWZ
