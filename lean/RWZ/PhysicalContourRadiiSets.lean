import RWZ.PhysicalContourRadiiCountable

namespace RWZ.PhysicalContourRadii
open Set Filter Metric Complex ExteriorJost FrequencyContourMeromorphic
open scoped Topology

/-- All possible full-kernel singularities from one physical parity:
BOTH strict banks, BOTH conservative cut sets. No numerator-dependent
cancellation or missing low-N classification removes any member. -/
noncomputable def parityPossible (p : Parity) (ell : ℕ) (hell : 2≤ell) : Set ℂ :=
  ((fun s : ℂ => Complex.I*s) '' strictZeros p ell hell 1) ∪
  ((fun s : ℂ => Complex.I*s) '' strictZeros p ell hell (-1)) ∪
  ((fun ν : ℝ => -Complex.I*(ν:ℂ)) '' possibleCutPoles p ell hell 1) ∪
  ((fun ν : ℝ => -Complex.I*(ν:ℂ)) '' possibleCutPoles p ell hell (-1))

noncomputable def allPossible (ell : ℕ) (hell : 2≤ell) : Set ℂ :=
  insert 0 (parityPossible .axial ell hell ∪ parityPossible .polar ell hell)

/-- Signed and absolute Cartesian projections, plus0 to keep new grid
levels nonaxis. The cut axis itself is handled by the separate slit consumer. -/
noncomputable def badLevels (ell : ℕ) (hell : 2≤ell) : Set ℝ :=
  (Complex.re '' allPossible ell hell) ∪ (Complex.im '' allPossible ell hell) ∪
  ((fun k : ℂ => |k.re|) '' allPossible ell hell) ∪
  ((fun k : ℂ => |k.im|) '' allPossible ell hell) ∪ {0}

theorem actual_parity_possible_countable (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    (parityPossible p ell hell).Countable :=
  ((((actual_strict_zeros_countable p ell hell (σ:=1) (Or.inl rfl)).image _).union
    ((actual_strict_zeros_countable p ell hell (σ:= -1) (Or.inr rfl)).image _)).union
    ((actual_cut_possible_countable p ell hell (σ:=1) (Or.inl rfl)).image _)).union
    ((actual_cut_possible_countable p ell hell (σ:= -1) (Or.inr rfl)).image _)

theorem actual_all_possible_countable (ell : ℕ) (hell : 2≤ell) :
    (allPossible ell hell).Countable :=
  ((actual_parity_possible_countable .axial ell hell).union
    (actual_parity_possible_countable .polar ell hell)).insert 0

theorem actual_bad_levels_countable (ell : ℕ) (hell : 2≤ell) :
    (badLevels ell hell).Countable := by
  have h := actual_all_possible_countable ell hell
  exact ((((h.image _).union (h.image _)).union (h.image _)).union (h.image _)).union (countable_singleton 0)

/-- Explicit inclusion of the actual physical strict-bank W zeros.
No desired spectral enumeration or full-W nonzero premise is supplied. -/
theorem actual_strict_zero_retained (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s∈rayDampingDomain σ)
    (hW : ContinuedUP.fullW p ell hell σ s=0) : Complex.I*s∈allPossible ell hell := by
  have hp : Complex.I*s∈parityPossible p ell hell := by
    rcases hσ with rfl|rfl
    · exact Or.inl (Or.inl (Or.inl ⟨s,⟨hs,hW⟩,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨s,⟨hs,hW⟩,rfl⟩))
  apply mem_insert_of_mem
  cases p with
  | axial => exact Or.inl hp
  | polar => exact Or.inr hp

theorem actual_cut_possible_retained (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : ν∈possibleCutPoles p ell hell σ) :
    -Complex.I*(ν:ℂ)∈allPossible ell hell := by
  have hp : -Complex.I*(ν:ℂ)∈parityPossible p ell hell := by
    rcases hσ with rfl|rfl
    · exact Or.inl (Or.inr ⟨ν,hν,rfl⟩)
    · exact Or.inr ⟨ν,hν,rfl⟩
  apply mem_insert_of_mem
  cases p with
  | axial => exact Or.inl hp
  | polar => exact Or.inr hp

end RWZ.PhysicalContourRadii
