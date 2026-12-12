import RWZ.HorizonSplitResidueUpperFull
import RWZ.HorizonSplitResidueUpperNeighborhood

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000

/-- The physical reflected split is defined by the actual UP connection
coefficients B/A, not by subtraction of a prescribed full kernel. -/
noncomputable def horizonUpperReflectedSplit (d : PhysicalHorizonExpansion)
    (s : ℂ) (X Y : ℝ) : ℂ :=
  horizonConnectedReflectedSplit d s (horizonUpperUP d.V s) X Y

noncomputable def horizonUpperReflectedSplitK (d : PhysicalHorizonExpansion)
    (k : ℂ) (X Y : ℝ) : ℂ := horizonUpperReflectedSplit d (-Complex.I*k) X Y

theorem horizon_upper_reflected_eq_full_sub_direct (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) {s : ℂ} (hs : s ∈ complexHorizonDomain d.V)
    (hms : HorizonNonresonant (-s)) (X Y : ℝ) :
    horizonUpperReflectedSplit d s X Y =
      upperUnitJostGreen hVi d.continuous (Complex.I*s) X Y-horizonDirectSplit d s X Y := by
  calc
    _ = horizonUpQuotient d s (GreenKernel.upSolution hs.1 hVi d.continuous hs.2).value X Y-
        horizonDirectSplit d s X Y :=
      horizon_physical_up_reflected_is_difference d hVi s hs.1 hs.2 hms X Y
    _ = horizonUpperQuotient d.V s X Y-horizonDirectSplit d s X Y := by
      rw [horizon_physical_up_quotient_is_radialKernel d hVi s hs.1 hs.2,
        horizon_upper_quotient_eq_radialKernel hVi d.continuous hs]
    _ = _ := by rw [horizon_upper_unit_jost_eq_quotient hVi d.continuous hs]

theorem horizon_upper_pia_full_analytic (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    AnalyticAt ℂ (fun s => upperUnitJostGreen hVi d.continuous (Complex.I*s) X Y) ((N:ℂ)/2) :=
  horizon_upper_unit_jost_analytic hVi d.continuous (horizon_upper_pia_domain N hN hQ) X Y

theorem horizon_upper_pia_reflected_eventually_eq_difference (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    (fun s => horizonUpperReflectedSplit d s X Y) =ᶠ[𝓝[≠] ((N:ℂ)/2)]
      horizonReflectedDifference (fun s => upperUnitJostGreen hVi d.continuous (Complex.I*s) X Y) d X Y := by
  filter_upwards [horizon_upper_pia_eventually_domain N hN hQ,
    horizon_upper_pia_eventually_nonresonant N] with s hs hn
  exact horizon_upper_reflected_eq_full_sub_direct d hVi hs hn X Y

/-- Actual coefficient-defined reflected meromorphy. Full UHP analyticity
and the punctured connection identity are proved inputs, not hypotheses. -/
theorem horizon_upper_pia_reflected_meromorphic (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    MeromorphicAt (fun s => horizonUpperReflectedSplit d s X Y) ((N:ℂ)/2) := by
  have h := horizon_reflected_meromorphic_if_full_regular _ d X Y _
    (horizon_upper_pia_full_analytic d hVi N hN hQ X Y) (horizon_direct_pia_meromorphic d N hN X Y)
  exact h.congr (horizon_upper_pia_reflected_eventually_eq_difference d hVi N hN hQ X Y).symm

/-- The actual PIA reflected residue, with no full no-pole/analyticity premise.
Only the primitive physical expansion, L1 potential and Q<N/2 are inputs. -/
theorem horizon_upper_pia_reflected_residue (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*horizonUpperReflectedSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-horizonDirectResidue d N X Y)) := by
  have h := horizon_pia_reflected_residue_conditional _ d N hN X Y
    (horizon_upper_pia_full_analytic d hVi N hN hQ X Y)
  apply h.congr'
  filter_upwards [horizon_upper_pia_reflected_eventually_eq_difference d hVi N hN hQ X Y] with s hs
  change (s-(N:ℂ)/2)*horizonReflectedDifference _ d X Y s =
    (s-(N:ℂ)/2)*horizonUpperReflectedSplit d s X Y
  rw [hs]

theorem horizon_upper_pia_reflected_k_residue (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonUpperReflectedSplitK d k X Y)
      (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 (-Complex.I*horizonDirectResidue d N X Y)) := by
  simpa only [horizonUpperReflectedSplitK,mul_neg,neg_mul] using horizon_residue_s_to_k _ _ _
    (horizon_upper_pia_reflected_residue d hVi N hN hQ X Y)

theorem horizon_upper_pia_split_sum_residue (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(N:ℂ)/2)*(horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y))
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 0) := by
  have h := (horizon_direct_pia_residue d N hN X Y).add (horizon_upper_pia_reflected_residue d hVi N hN hQ X Y)
  simp only [add_neg_cancel] at h
  convert h using 1
  funext s
  change (s-(N:ℂ)/2)*(horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y) =
    (s-(N:ℂ)/2)*horizonDirectSplit d s X Y+(s-(N:ℂ)/2)*horizonUpperReflectedSplit d s X Y
  ring

/-- The punctured sum tends to the actual full upper Green value. This does
not identify the separately assigned resonant point values of the splits. -/
theorem horizon_upper_pia_split_sum_limit (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2) (X Y : ℝ) :
    Tendsto (fun s => horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y)
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (upperUnitJostGreen hVi d.continuous (Complex.I*((N:ℂ)/2)) X Y)) := by
  have h := (horizon_upper_pia_full_analytic d hVi N hN hQ X Y).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {((N:ℂ)/2)}ᶜ))
  apply h.congr'
  filter_upwards [horizon_upper_pia_reflected_eventually_eq_difference d hVi N hN hQ X Y] with s hs
  change upperUnitJostGreen hVi d.continuous (Complex.I*s) X Y =
    horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y
  rw [hs]
  unfold horizonReflectedDifference
  ring

theorem horizon_upper_reflected_k_residues_eventually (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (X Y : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      Tendsto (fun k : ℂ => (k-Complex.I*((N:ℂ)/2))*horizonUpperReflectedSplitK d k X Y)
        (𝓝[≠] (Complex.I*((N:ℂ)/2))) (𝓝 (-Complex.I*horizonDirectResidue d N X Y)) := by
  filter_upwards [horizon_upper_pia_eventually_above_mass d.V] with N hN
  exact horizon_upper_pia_reflected_k_residue d hVi N hN.1 hN.2 X Y

end RWZ
