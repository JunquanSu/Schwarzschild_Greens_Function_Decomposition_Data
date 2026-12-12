import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace RWZ
open Filter Set
open scoped Topology

/-- The real inverse-log constraint on the actual scaled NIA radius.
It is a geometric relation, not the polynomial lower bound. -/
def sphericalSheetConstraint (A ν : ℝ) (z : ℂ) : Prop :=
  z.re = -ν*A+ν*Real.log ‖z+(ν:ℂ)‖-ν*Real.log ν

/-- A nonimaginary, nonzero fixed root has a whole neighborhood avoided by
every sufficiently small actual scaled inverse-log curve. Merely avoiding
the root itself would not give a quantitative reference estimate. -/
theorem spherical_sheet_root_separation (A : ℝ) {r : ℂ}
    (hr0 : r ≠ 0) (hrr : r.re ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ z : ℂ, sphericalSheetConstraint A ν z → δ ≤ ‖z-r‖ := by
  classical
  let F : ℝ × ℂ → ℝ := fun q =>
    -q.1*A+q.1*Real.log ‖q.2+(q.1:ℂ)‖-q.1*Real.log q.1-q.2.re
  have hlog : ContinuousAt (fun q : ℝ × ℂ => Real.log ‖q.2+(q.1:ℂ)‖) (0,r) := by
    apply ContinuousAt.log
    · fun_prop
    · simpa using norm_ne_zero_iff.mpr hr0
  have hmul : ContinuousAt (fun q : ℝ × ℂ => q.1*Real.log q.1) (0,r) :=
    Real.continuous_mul_log.continuousAt.comp continuousAt_fst
  have hF : ContinuousAt F (0,r) := by
    exact (((continuousAt_fst.neg.mul_const A).add
      (continuousAt_fst.mul hlog)).sub hmul).sub
        (Complex.continuous_re.continuousAt.comp continuousAt_snd)
  have hFn : F (0,r) ≠ 0 := by simpa [F] using neg_ne_zero.mpr hrr
  have he : {q | F q ≠ 0} ∈ 𝓝 ((0:ℝ),r) := hF.eventually_ne hFn
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨δ,hδ,?_⟩
  have hu' : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ∈ u :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hu
  filter_upwards [hu'] with ν hν z hz
  by_contra hn
  have hzv : z ∈ v := hball (by simpa [Metric.mem_ball,dist_eq_norm] using lt_of_not_ge hn)
  have hne : F (ν,z) ≠ 0 := huv (show (ν,z) ∈ u ×ˢ v from ⟨hν,hzv⟩)
  apply hne
  dsimp [F]
  exact sub_eq_zero.mpr hz.symm

end RWZ
