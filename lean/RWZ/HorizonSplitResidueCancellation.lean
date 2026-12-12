import RWZ.HorizonSplitResidueConnection

namespace RWZ
open Set Filter
open scoped Topology

/-- The reflected difference of a supplied full kernel and the actual direct
split. A physical full UP/Green continuation is not constructed here. -/
noncomputable def horizonReflectedDifference (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (X Y : ℝ) (s : ℂ) : ℂ := full s-horizonDirectSplit d s X Y

/-- Conditional cancellation only: analyticity of the supplied full kernel
at this point is an explicit no-pole premise. It remains OPEN for an actual
physical continued UP Green family at the target resonances. -/
theorem horizon_reflected_residue_if_full_regular (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (X Y : ℝ) (s0 R : ℂ) (hfull : AnalyticAt ℂ full s0)
    (hdir : Tendsto (fun s : ℂ => (s-s0)*horizonDirectSplit d s X Y) (𝓝[≠] s0) (𝓝 R)) :
    Tendsto (fun s : ℂ => (s-s0)*horizonReflectedDifference full d X Y s)
      (𝓝[≠] s0) (𝓝 (-R)) := by
  have hp : Tendsto (fun s : ℂ => s-s0) (𝓝[≠] s0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const s0 :
      Tendsto (fun s : ℂ => s-s0) (𝓝[≠] s0) (𝓝 (s0-s0)))
  have hf := hfull.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {s0}ᶜ))
  have h := (hp.mul hf).sub hdir
  simp only [zero_mul,zero_sub] at h
  convert h using 1
  funext s
  unfold horizonReflectedDifference
  ring

theorem horizon_pia_reflected_residue_conditional (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) (hfull : AnalyticAt ℂ full ((N:ℂ)/2)) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonReflectedDifference full d X Y s)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-horizonDirectResidue d N X Y)) :=
  horizon_reflected_residue_if_full_regular full d X Y _ _ hfull (horizon_direct_pia_residue d N hN X Y)

theorem horizon_nia_reflected_residue_conditional (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) (hfull : AnalyticAt ℂ full (-(N:ℂ)/2)) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*horizonReflectedDifference full d X Y s)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (-horizonDirectResidue d N X Y)) := by
  have hdir : Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2))*horizonDirectSplit d s X Y)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (horizonDirectResidue d N X Y)) := by
    simpa only [neg_div,sub_neg_eq_add] using horizon_direct_nia_residue d N hN X Y
  simpa only [neg_div,sub_neg_eq_add] using horizon_reflected_residue_if_full_regular full d X Y _ _ hfull hdir

theorem horizon_reflected_meromorphic_if_full_regular (full : ℂ → ℂ)
    (d : PhysicalHorizonExpansion) (X Y : ℝ) (s0 : ℂ) (hfull : AnalyticAt ℂ full s0)
    (hdir : MeromorphicAt (fun s => horizonDirectSplit d s X Y) s0) :
    MeromorphicAt (horizonReflectedDifference full d X Y) s0 :=
  hfull.meromorphicAt.sub' hdir

/-- Explicit conditional sum cancellation. The full kernel's analyticity is
still a premise; neither the actual physical no-pole claim nor a mode-series
convergence claim is a consequence of defining a reflected difference. -/
theorem horizon_split_sum_residue_conditional (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (X Y : ℝ) (s0 R : ℂ) (hfull : AnalyticAt ℂ full s0)
    (hdir : Tendsto (fun s : ℂ => (s-s0)*horizonDirectSplit d s X Y) (𝓝[≠] s0) (𝓝 R)) :
    Tendsto (fun s : ℂ => (s-s0)*(horizonDirectSplit d s X Y+horizonReflectedDifference full d X Y s))
      (𝓝[≠] s0) (𝓝 0) := by
  have hr := horizon_reflected_residue_if_full_regular full d X Y s0 R hfull hdir
  have h := hdir.add hr
  simp only [add_neg_cancel] at h
  convert h using 1
  funext s
  change (s-s0)*(horizonDirectSplit d s X Y+horizonReflectedDifference full d X Y s) =
    (s-s0)*horizonDirectSplit d s X Y+(s-s0)*horizonReflectedDifference full d X Y s
  ring

theorem horizon_pia_reflected_k_residue_conditional (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) (hfull : AnalyticAt ℂ full ((N:ℂ)/2)) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonReflectedDifference full d X Y (-Complex.I*k))
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 (-Complex.I*horizonDirectResidue d N X Y)) := by
  simpa only [mul_neg,neg_mul] using horizon_residue_s_to_k _ _ _
    (horizon_pia_reflected_residue_conditional full d N hN X Y hfull)

theorem horizon_nia_reflected_k_residue_conditional (full : ℂ → ℂ) (d : PhysicalHorizonExpansion)
    (N : ℕ) (hN : 0 < N) (X Y : ℝ) (hfull : AnalyticAt ℂ full (-(N:ℂ)/2)) :
    Tendsto (fun k : ℂ => (k-Complex.I*(-(N:ℂ)/2))*horizonReflectedDifference full d X Y (-Complex.I*k))
      (𝓝[≠] (Complex.I*(-(N:ℂ)/2))) (𝓝 (-Complex.I*horizonDirectResidue d N X Y)) := by
  have hr : Tendsto (fun s : ℂ => (s-(-(N:ℂ)/2))*horizonReflectedDifference full d X Y s)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (-horizonDirectResidue d N X Y)) := by
    simpa only [neg_div,sub_neg_eq_add] using horizon_nia_reflected_residue_conditional full d N hN X Y hfull
  simpa only [mul_neg,neg_mul] using horizon_residue_s_to_k _ _ _ hr

end RWZ
