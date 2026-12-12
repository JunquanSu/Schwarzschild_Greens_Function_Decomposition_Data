import RWZ.PhysicalBankMeromorphic
import RWZ.FrequencyContourMeromorphicPoles
import Mathlib.Topology.Algebra.Module.Cardinality

namespace RWZ.PhysicalContourRadii
open Set Filter Metric Complex ExteriorJost FrequencyContourMeromorphic
open scoped Topology

noncomputable def strictZeros (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) : Set ℂ :=
  {s | s ∈ rayDampingDomain σ ∧ ContinuedUP.fullW p ell hell σ s=0}

/-- Actual strict-bank full-W zeros are countable. No global nonzero W,
complete spectral enumeration or asymptotic model is supplied. -/
theorem actual_strict_zeros_countable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) : (strictZeros p ell hell σ).Countable := by
  let S := strictZeros p ell hell σ
  have hd : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro s hs
    rw [←disjoint_iff,disjoint_principal_right]
    filter_upwards [PhysicalBankMeromorphic.actual_fullW_isolated p ell hell hσ hs.1] with z hz
    exact fun hzs => hz hzs.2
  letI := hd
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp (inferInstance : TopologicalSpace.SeparableSpace S))

/-- The conservative actual cut-pole set includes ALL lattice points;
unknown low-N genuine poles are not silently removed. -/
theorem actual_cut_possible_countable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) : (possibleCutPoles p ell hell σ).Countable := by
  let S := possibleCutPoles p ell hell σ
  have hd : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro ν hν
    obtain ⟨r,hr,hb⟩ := actual_possible_poles_isolated p ell hell hσ hν.1
    rw [←disjoint_iff,disjoint_principal_right]
    have hball : ∀ᶠ t in 𝓝[≠] ν,t ∈ ball ν r :=
      nhdsWithin_le_nhds (ball_mem_nhds ν hr)
    filter_upwards [hball,self_mem_nhdsWithin] with t ht hne
    exact fun htS => hne (hb t ht htS)
  letI := hd
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp (inferInstance : TopologicalSpace.SeparableSpace S))

end RWZ.PhysicalContourRadii
