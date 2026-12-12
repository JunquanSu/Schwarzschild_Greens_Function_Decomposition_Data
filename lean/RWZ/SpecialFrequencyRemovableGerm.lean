import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
A removable germ built by dividing out the zero of the actual regularized
function. The value of the original function at the marked point plays no
role. Existing Mathlib removable-singularity and dslope instruments are
composed; no local family, desired analytic germ or finite selection is
postulated. The physical consumer discharges both hypotheses below.
-/

namespace RWZ
open Filter Set
open scoped Topology

noncomputable def removableGerm (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  dslope (fun s => (s-c)*f s) c

theorem removable_germ_eq_off_point (f : ℂ → ℂ) (c : ℂ) {s : ℂ} (hs : s ≠ c) :
    removableGerm f c s = f s := by
  simpa only [removableGerm, smul_eq_mul] using dslope_sub_smul_of_ne f hs

theorem removable_germ_finite_value (f : ℂ → ℂ) (c : ℂ) :
    removableGerm f c c = deriv (fun s => (s-c)*f s) c := dslope_same _ _

theorem removable_germ_punctured_eq (f : ℂ → ℂ) (c : ℂ) :
    removableGerm f c =ᶠ[𝓝[≠] c] f := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact removable_germ_eq_off_point f c hs

theorem removable_regularized_analytic {f : ℂ → ℂ} {c : ℂ}
    (hf : MeromorphicAt f c)
    (hzero : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 0)) :
    AnalyticAt ℂ (fun s => (s-c)*f s) c := by
  have hd : ∀ᶠ s in 𝓝[≠] c, DifferentiableAt ℂ (fun z => (z-c)*f z) s := by
    filter_upwards [hf.eventually_analyticAt] with s hs
    exact (differentiableAt_id.sub_const c).mul hs.differentiableAt
  have hc : ContinuousAt (fun s => (s-c)*f s) c := by
    rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]
    simpa only [sub_self, zero_mul] using
      And.intro hzero (tendsto_pure_nhds (fun s => (s-c)*f s) c)
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc

theorem removable_germ_analytic {f : ℂ → ℂ} {c : ℂ}
    (hf : MeromorphicAt f c)
    (hzero : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 0)) :
    AnalyticAt ℂ (removableGerm f c) c := by
  have ha := removable_regularized_analytic hf hzero
  have hc : ContinuousAt (removableGerm f c) c :=
    continuousAt_dslope_same.mpr ha.differentiableAt
  have hd : ∀ᶠ s in 𝓝[≠] c, DifferentiableAt ℂ (removableGerm f c) s := by
    filter_upwards [hf.eventually_analyticAt, self_mem_nhdsWithin] with s hs hne
    apply hs.differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hne] with z hz
    exact removable_germ_eq_off_point f c hz
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc

theorem removable_germ_limit {f : ℂ → ℂ} {c : ℂ}
    (hf : MeromorphicAt f c)
    (hzero : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 0)) :
    Tendsto f (𝓝[≠] c) (𝓝 (removableGerm f c c)) := by
  exact ((removable_germ_analytic hf hzero).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' (removable_germ_punctured_eq f c)

theorem removable_germ_unique_value {f g : ℂ → ℂ} {c : ℂ}
    (hf : MeromorphicAt f c)
    (hzero : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 0))
    (hg : ContinuousAt g c) (heq : g =ᶠ[𝓝[≠] c] f) :
    g c = removableGerm f c c := by
  exact tendsto_nhds_unique
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (removable_germ_limit hf hzero)

end RWZ
