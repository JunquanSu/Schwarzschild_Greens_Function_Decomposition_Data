import RWZ.HorizonSplitResidueMeromorphic
import RWZ.HorizonSplitResiduePhysicalUP
import RWZ.HorizonSplitResidueCancellation

namespace RWZ
open Set Filter
open scoped Topology

/-- Actual RW potential and Taylor coefficients, at both paper k poles. -/
theorem physical_rw_direct_split_k_residues (L : ℝ) (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonDirectSplitK (physicalRWExpansion L) k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2)))
      (𝓝 (Complex.I*(physicalSourceResidue (physicalRWCoeff L) N/(N:ℂ)*
        physicalRWCanonicalHorizon L ((N:ℂ)/2) X*physicalRWCanonicalHorizon L ((N:ℂ)/2) Y))) ∧
    Tendsto (fun k : ℂ => (k-Complex.I*(-(N:ℂ)/2))*horizonDirectSplitK (physicalRWExpansion L) k X Y)
      (𝓝[≠] (Complex.I*(-(N:ℂ)/2)))
      (𝓝 (Complex.I*(physicalSourceResidue (physicalRWCoeff L) N/(N:ℂ)*
        physicalRWCanonicalHorizon L ((N:ℂ)/2) X*physicalRWCanonicalHorizon L ((N:ℂ)/2) Y))) :=
  ⟨horizon_direct_pia_k_residue (physicalRWExpansion L) N hN X Y,
    horizon_direct_nia_k_residue (physicalRWExpansion L) N hN X Y⟩

theorem physical_zerilli_direct_split_k_residues (lam : ℝ) (hlam : 2 ≤ lam)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonDirectSplitK (physicalZerilliExpansion lam hlam) k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2)))
      (𝓝 (Complex.I*(physicalSourceResidue (physicalZerilliCoeff lam) N/(N:ℂ)*
        physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) X*
        physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) Y))) ∧
    Tendsto (fun k : ℂ => (k-Complex.I*(-(N:ℂ)/2))*horizonDirectSplitK (physicalZerilliExpansion lam hlam) k X Y)
      (𝓝[≠] (Complex.I*(-(N:ℂ)/2)))
      (𝓝 (Complex.I*(physicalSourceResidue (physicalZerilliCoeff lam) N/(N:ℂ)*
        physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) X*
        physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) Y))) :=
  ⟨horizon_direct_pia_k_residue (physicalZerilliExpansion lam hlam) N hN X Y,
    horizon_direct_nia_k_residue (physicalZerilliExpansion lam hlam) N hN X Y⟩

/-- A nonzero obstruction produces a nonzero actual direct residue at some
finite observer. The far-left nonzero value follows from the unit limit. -/
theorem horizon_direct_nonzero_residue_somewhere (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (hc : physicalSourceResidue d.w N ≠ 0) :
    ∃ X : ℝ, horizonDirectResidue d N X X ≠ 0 := by
  have hp : 0 < (((N:ℂ)/2).re) := by simp; exact_mod_cast hN
  have hu := (canonical_horizon_unit_state d ((N:ℂ)/2) hp).1
  obtain ⟨X,hX⟩ := (hu.eventually_ne one_ne_zero).exists
  have hH : canonicalHorizon d ((N:ℂ)/2) X ≠ 0 := by
    intro he
    simp only [he,zero_div] at hX
    exact hX rfl
  refine ⟨X,?_⟩
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hc (by exact_mod_cast hN.ne')) hH) hH

end RWZ
