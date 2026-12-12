import RWZ.SpectralContourCompletionLeftCanonical
import RWZ.ReflectedLowerContoursIdentity

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

/-- Literal Fourier-weighted canonical horizon direct component. -/
noncomputable def leftDirectIntegrand (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(T:ℂ))*horizonDirectSplit (horizonArcExpansion p ell hell) (-I*k) X Y

theorem left_direct_s_meromorphic (d : PhysicalHorizonExpansion) (X Y : ℝ) (s0 : ℂ) :
    MeromorphicAt (fun s=>horizonDirectSplit d s X Y) s0 := by
  have hp := left_canonical_meromorphic d (min X Y) s0
  have hm : MeromorphicAt (fun s=>canonicalHorizon d (-s) (max X Y)) s0 := by
    simpa only [neg_one_mul] using horizon_meromorphic_linear_comp (-1) s0 (by norm_num)
      (by simpa only [neg_one_mul] using left_canonical_meromorphic d (max X Y) (-s0))
  have hd : AnalyticAt ℂ (fun s : ℂ=> -2*s) s0 := by fun_prop
  exact (hp.mul' hm).div' hd.meromorphicAt

theorem actual_left_direct_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (k0 : ℂ) : MeromorphicAt (leftDirectIntegrand p ell hell T X Y) k0 := by
  have hs := left_direct_s_meromorphic (horizonArcExpansion p ell hell) X Y (-I*k0)
  have hc := horizon_meromorphic_linear_comp (-I) k0 (neg_ne_zero.mpr I_ne_zero) hs
  have he : AnalyticAt ℂ (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))) k0 := by fun_prop
  exact he.meromorphicAt.mul' hc

theorem left_direct_s_analytic (d : PhysicalHorizonExpansion) (X Y : ℝ) {s0 : ℂ}
    (h0 : s0≠0) (hn : HorizonNonresonant s0) (hm : HorizonNonresonant (-s0)) :
    AnalyticAt ℂ (fun s=>horizonDirectSplit d s X Y) s0 := by
  have hp := left_canonical_nonresonant_analytic d (min X Y) s0 hn
  have hm' := (left_canonical_nonresonant_analytic d (max X Y) (-s0) hm).comp
    (by fun_prop : AnalyticAt ℂ (fun s : ℂ=> -s) s0)
  exact (hp.mul hm').div (analyticAt_const.mul analyticAt_id) (mul_ne_zero (by norm_num) h0)

/-- The physical direct component has no STRICT-bank poles. Its only
finite nonzero exceptions lie on the actual imaginary half-integer axis. -/
theorem actual_left_direct_strict_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {σ : ℝ} {k : ℂ} (hs : 0<σ*k.re) :
    AnalyticAt ℂ (leftDirectIntegrand p ell hell T X Y) k := by
  have hd := (physical_bank_dictionary σ k).mpr hs
  have hm : -(-I*k)∈rayDampingDomain (-σ) := by
    change 0<(damping (-(-I*k)) (-σ)).re
    rw [RightJost.opposite_damping]
    exact hd
  have hs0 : -I*k≠0 := ((ContinuedUP.strict_subset_closed σ) hd).2
  have ha := left_direct_s_analytic (horizonArcExpansion p ell hell) X Y hs0
    (full_kernel_bank_nonresonant hd) (full_kernel_bank_nonresonant hm)
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ=>Complex.exp (-I*z*(T:ℂ))) k).mul
    (ha.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ=> -I*z) k))

end RWZ.SpectralContourCompletion
