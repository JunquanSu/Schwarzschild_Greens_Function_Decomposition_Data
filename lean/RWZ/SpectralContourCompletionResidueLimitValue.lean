import RWZ.SpectralContourCompletionResidueCanonical
import Mathlib.Analysis.Complex.RemovableSingularity

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset
open scoped Topology

/-- A genuine first-factor punctured limit identifies ANY valid raw
clearing coefficient. The first-factor value is explicitly FILLED at the
center before removable-singularity is used; raw pole-center values are
never asserted analytic with a nonzero residue. -/
theorem clearing_residue_of_punctured_limit {f : ℂ→ℂ} {a r : ℂ} {m : ℕ}
    (hm : AnalyticAt ℂ (fun z => (z-a)^(m+1)*f z) a)
    (hlim : Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 r)) :
    iteratedDeriv m (fun z => (z-a)^(m+1)*f z) a/(m.factorial:ℂ)=r := by
  classical
  let A := fun z : ℂ => (z-a)^(m+1)*f z
  let B := Function.update (fun z : ℂ => (z-a)*f z) a r
  have hBcont : ContinuousAt B a := continuousAt_update_same.mpr hlim
  have hBdiff : ∀ᶠ z in 𝓝[≠] a,DifferentiableAt ℂ B z := by
    filter_upwards [hm.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hza
    have hQ : AnalyticAt ℂ (fun w : ℂ => A w/(w-a)^m) z :=
      hz.div ((analyticAt_id.sub analyticAt_const).pow m) (pow_ne_zero m (sub_ne_zero.mpr hza))
    have he : (fun w : ℂ => A w/(w-a)^m)=ᶠ[𝓝 z] B := by
      filter_upwards [isOpen_ne.mem_nhds hza] with w hwa
      dsimp only [A,B]
      rw [Function.update_of_ne hwa]
      field_simp [sub_ne_zero.mpr hwa]
      ring
    exact (hQ.congr he).differentiableAt
  have hBA : AnalyticAt ℂ B a :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hBdiff hBcont
  have hBeq : (fun z : ℂ => (z-a)^2*f z)=(fun z : ℂ => (z-a)*B z) := by
    funext z
    by_cases hz : z=a
    · subst z
      simp
    · dsimp only [B]
      rw [Function.update_of_ne hz]
      ring
  have hB1 : AnalyticAt ℂ (fun z : ℂ => (z-a)^(1+1)*f z) a := by
    change AnalyticAt ℂ (fun z : ℂ => (z-a)^2*f z) a
    rw [hBeq]
    exact (analyticAt_id.sub analyticAt_const).mul hBA
  have hder : HasDerivAt (fun z : ℂ => (z-a)*B z) r a := by
    convert ((hasDerivAt_id a).sub_const a).mul hBA.differentiableAt.hasDerivAt using 1
    simp [B]
  have hcoef := clearing_residue_unique hm hB1
  simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,hBeq,hder.deriv] using hcoef

end RWZ.SpectralContourCompletion
