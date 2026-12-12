import RWZ.HorizonObstructionParity
import RWZ.FrequencyContourMeromorphicPoles

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

/-- Proper pole clearing: the raw product would assign zero at the
pole even when its actual limiting residue is nonzero. This uses the
existing analytic removable-germ construction,not an unchecked axiom. -/
noncomputable def clearPole (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  removableGerm (fun s => (s-c)*f s) c

theorem clearPole_off_point (f : ℂ → ℂ) (c : ℂ) {s : ℂ} (hs : s≠c) :
    clearPole f c s=(s-c)*f s := removable_germ_eq_off_point _ _ hs

theorem clearPole_analytic {f : ℂ → ℂ} {c a : ℂ} (hf : MeromorphicAt f c)
    (hr : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 a)) :
    AnalyticAt ℂ (clearPole f c) c := by
  have hg : MeromorphicAt (fun s => (s-c)*f s) c :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt.mul' hf
  have hz : Tendsto (fun s => (s-c)*((s-c)*f s)) (𝓝[≠] c) (𝓝 0) := by
    have ht := ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const c).mul hr
    simpa only [sub_self,zero_mul] using ht
  exact removable_germ_analytic hg hz

theorem clearPole_value {f : ℂ → ℂ} {c a : ℂ} (hf : MeromorphicAt f c)
    (hr : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 a)) : clearPole f c c=a := by
  have hlim : Tendsto (fun s => (s-c)*f s) (𝓝[≠] c) (𝓝 (clearPole f c c)) := by
    apply ((clearPole_analytic hf hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact clearPole_off_point f c hs
  exact tendsto_nhds_unique hlim hr

end RWZ.HorizonCutCancellation
