import RWZ.OriginASResidue
import Mathlib.Analysis.Meromorphic.Order

namespace RWZ
open Set Filter
open scoped Topology

theorem origin_as_residue_meromorphic (ell : ℕ) :
    MeromorphicAt (originASResidueDensity ell) 0 := by
  have ha := origin_as_residue_regularizer_analytic ell (ρ:=0) (by norm_num)
  apply (ha.meromorphicAt.div (MeromorphicAt.id 0)).congr
  filter_upwards [self_mem_nhdsWithin] with ρ h0
  exact (origin_as_residue_density_identity ell h0).symm

/-- A genuine simple pole of the ACTUAL squared physical wave times
source measure. Meromorphy and order are derived, not assumed. -/
theorem origin_as_residue_origin_simple_pole (ell : ℕ) (hell : 2≤ell) :
    (origin_as_residue_meromorphic ell).order=(-1:ℤ) := by
  apply (origin_as_residue_meromorphic ell).order_eq_int_iff.mpr
  refine ⟨originASResidueRegularizer ell,
    origin_as_residue_regularizer_analytic ell (ρ:=0) (by norm_num),?_,?_⟩
  · rw [origin_as_residue_regularizer_zero]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (origin_as_outgoing_numerator_zero_nonzero ell hell))
  · filter_upwards [self_mem_nhdsWithin] with ρ h0
    rw [origin_as_residue_density_identity ell h0]
    simp only [sub_zero,zpow_neg_one,smul_eq_mul,div_eq_mul_inv,mul_comm]

end RWZ
