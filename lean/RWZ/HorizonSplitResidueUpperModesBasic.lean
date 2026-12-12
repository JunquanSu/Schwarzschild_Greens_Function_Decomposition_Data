import RWZ.HorizonSplitResidueUpper
import RWZ.HorizonPhysicalModes

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000

/-- One deterministic suffix, with no low-N Neumann assignment. -/
noncomputable def horizonUpperModesStart (V : ℝ → ℝ) : ℕ :=
  max 1 (Nat.ceil (2*potentialMass V)+1)

theorem horizon_upper_modes_start_pos (V : ℝ → ℝ) : 0 < horizonUpperModesStart V :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem horizon_upper_modes_suffix_pos (V : ℝ → ℝ) (n : ℕ) :
    0 < n+horizonUpperModesStart V := by
  have h := horizon_upper_modes_start_pos V
  omega

theorem horizon_upper_modes_suffix_above_mass (V : ℝ → ℝ) (n : ℕ) :
    potentialMass V < ((n+horizonUpperModesStart V:ℕ):ℝ)/2 := by
  have hc : 2*potentialMass V ≤ (Nat.ceil (2*potentialMass V):ℝ) := Nat.le_ceil _
  have hmax : Nat.ceil (2*potentialMass V)+1 ≤ n+horizonUpperModesStart V :=
    (le_max_right _ _).trans (Nat.le_add_left _ _)
  have hr : (Nat.ceil (2*potentialMass V):ℝ)+1 ≤ ((n+horizonUpperModesStart V:ℕ):ℝ) := by
    exact_mod_cast hmax
  linarith

noncomputable def horizonUpperModesExpansion (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) : PhysicalHorizonExpansion :=
  match p with
  | .axial => physicalRWExpansion (multipoleL ell)
  | .polar => physicalZerilliExpansion ((multipoleL ell-2)/2) (horizon_mode_lambda_bound ell hell)

theorem horizon_upper_modes_potential (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    (horizonUpperModesExpansion p ell hell).V = physicalPotential p ell := by cases p <;> rfl

theorem horizon_upper_modes_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Integrable (horizonUpperModesExpansion p ell hell).V := by
  rw [horizon_upper_modes_potential]
  exact (physical_potential_properties p ell hell).2.1

theorem horizon_upper_modes_canonical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) :
    canonicalHorizon (horizonUpperModesExpansion p ell hell) s X = horizonModeCanonical p ell s X := by
  cases p with
  | axial => rfl
  | polar => simp only [horizonUpperModesExpansion,horizonModeCanonical,dif_pos (horizon_mode_lambda_bound ell hell)]; rfl

theorem horizon_upper_modes_coefficient (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (N : ℕ) :
    physicalSourceResidue (horizonUpperModesExpansion p ell hell).w N = horizonModeCoefficient p ell N := by
  cases p <;> rfl

theorem horizon_upper_modes_direct_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (N : ℕ) (X Y : ℝ) :
    Complex.I*horizonDirectResidue (horizonUpperModesExpansion p ell hell) N X Y =
      horizonModeResidueProduct p ell N X Y := by
  unfold horizonDirectResidue horizonModeResidueProduct horizonModeRadial
  rw [horizon_upper_modes_coefficient,horizon_upper_modes_canonical,horizon_upper_modes_canonical]
  ring

end RWZ
