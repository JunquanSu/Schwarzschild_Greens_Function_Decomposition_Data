import RWZ.HorizonOriginDirectNumerator
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace RWZ.HorizonOriginDirect
open Set Filter Complex
open scoped Topology

private theorem quotient_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {k : ℂ} (hk : k≠0) :
    weightedDirectK p ell hell T X Y k=numeratorK p ell hell T X Y k/k := by
  apply (eq_div_iff hk).mpr
  rw [mul_comm]
  exact (actual_numerator_identity p ell hell T X Y hk).symm

theorem actual_direct_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    MeromorphicAt (weightedDirectK p ell hell T X Y) 0 := by
  apply ((actual_numerator_analytic p ell hell T X Y).meromorphicAt.div'
    (analyticAt_id : AnalyticAt ℂ id (0:ℂ)).meromorphicAt).congr
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (quotient_identity p ell hell T X Y hk).symm

theorem actual_direct_numerator_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    numeratorK p ell hell T X Y 0≠0 := by
  rw [actual_numerator_at_zero]
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
    (actual_source_product_nonzero p ell hell X Y)

/-- The actual horizon DIRECT split has an exact simple pole at k=0,
for both physical parities and every finite source/observer. -/
theorem actual_direct_pole_order (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    (actual_direct_meromorphic p ell hell T X Y).order=(-1:ℤ) := by
  apply (actual_direct_meromorphic p ell hell T X Y).order_eq_int_iff.mpr
  refine ⟨numeratorK p ell hell T X Y,actual_numerator_analytic p ell hell T X Y,
    actual_direct_numerator_nonzero p ell hell T X Y,?_⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [quotient_identity p ell hell T X Y hk]
  simp only [sub_zero,zpow_neg_one,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem actual_direct_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun k : ℂ => k*weightedDirectK p ell hell T X Y k) (𝓝[≠] 0)
      (𝓝 (-Complex.I/2*sourceProduct p ell X Y)) := by
  have ht := (actual_numerator_analytic p ell hell T X Y).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  rw [actual_numerator_at_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact actual_numerator_identity p ell hell T X Y hk

/-- The subtracted actual pole has a finite derivative-defined part.
No numerical value for this subleading coefficient is asserted or used. -/
theorem actual_direct_finite_part (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun k : ℂ => weightedDirectK p ell hell T X Y k-
      (-Complex.I/2*sourceProduct p ell X Y)/k) (𝓝[≠] 0)
      (𝓝 (deriv (numeratorK p ell hell T X Y) 0)) := by
  have ht := (actual_numerator_analytic p ell hell T X Y).differentiableAt.hasDerivAt.tendsto_slope_zero
  simp only [zero_add,smul_eq_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [quotient_identity p ell hell T X Y hk,actual_numerator_at_zero]
  ring

end RWZ.HorizonOriginDirect
