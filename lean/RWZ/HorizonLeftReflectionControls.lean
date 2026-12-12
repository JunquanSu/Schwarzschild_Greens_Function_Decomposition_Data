import RWZ.HorizonLeftReflection
import RWZ.HorizonLeftReflectionDirectArc
import RWZ.HorizonSplitResidueUpperControls
import RWZ.PhysicalHorizonPoles

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_left_free_reflected_density (n : ℕ) (T X Y θ : ℝ) :
    horizonLeftReflectedDensity horizonSplitFreeExpansion n T X Y θ = 0 := by
  simp [horizonLeftReflectedDensity,horizon_upper_free_reflection_zero]

theorem horizon_left_free_absolute_arc (n : ℕ) (T X Y : ℝ) :
    (∫ θ in (0:ℝ)..π, ‖horizonLeftReflectedDensity horizonSplitFreeExpansion n T X Y θ‖) = 0 := by
  simp [horizon_left_free_reflected_density]

theorem horizon_left_phase_known :
    ‖Complex.exp (-Complex.I*Complex.I*(1:ℂ))‖ = Real.exp 1 := by
  norm_num [Complex.norm_exp]

theorem horizon_left_wrong_phase_rejected :
    ‖Complex.exp (-Complex.I*Complex.I*(1:ℂ))‖ ≠ Real.exp (-1) := by
  rw [horizon_left_phase_known]
  intro h
  have hh := Real.exp_injective h
  norm_num at hh

theorem horizon_left_anchor_phase_known :
    Real.exp 2*Real.exp (-4) = Real.exp (-2) := by rw [←Real.exp_add]; norm_num

theorem horizon_left_wrong_anchor_phase_rejected :
    Real.exp 2*Real.exp (-4) ≠ Real.exp 2 := by
  rw [horizon_left_anchor_phase_known]
  intro h
  have hh := Real.exp_injective h
  norm_num at hh

/-- A nonzero actual physical residue forces a nonzero reflected kernel
at a genuine upper construction point. Thus the actual estimates cannot
be certified by silently replacing all reflected kernels by zero. -/
theorem horizon_left_nonzero_from_actual_residue (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (N : ℕ) (hN : 0 < N) (hQ : potentialMass d.V < (N:ℝ)/2)
    (hc : physicalSourceResidue d.w N ≠ 0) :
    ∃ (X : ℝ) (s : ℂ), s ∈ complexHorizonDomain d.V ∧ HorizonNonresonant (-s) ∧
      horizonUpperReflectedSplit d s X X ≠ 0 := by
  obtain ⟨X,hX⟩ := horizon_direct_nonzero_residue_somewhere d N hN hc
  have ht := horizon_upper_pia_reflected_residue d hVi N hN hQ X X
  have hn := ht.eventually_ne (neg_ne_zero.mpr hX)
  obtain ⟨s,hs⟩ := ((horizon_upper_pia_eventually_domain N hN hQ).and
    ((horizon_upper_pia_eventually_nonresonant N).and hn)).exists
  refine ⟨X,s,hs.1,hs.2.1,?_⟩
  intro he
  apply hs.2.2
  simp [he]

theorem horizon_left_actual_rw_ell_two_nonzero :
    ∃ (X : ℝ) (s : ℂ), s ∈ complexHorizonDomain (physicalRW 6) ∧ HorizonNonresonant (-s) ∧
      horizonUpperReflectedSplit (physicalRWExpansion 6) s X X ≠ 0 := by
  obtain ⟨N,hN⟩ := ((physical_rw_source_residues_eventually_nonzero 6).and
    (horizon_upper_pia_eventually_above_mass (physicalRW 6))).exists
  exact horizon_left_nonzero_from_actual_residue (physicalRWExpansion 6)
    (physical_rw_integrable (by norm_num)) N hN.2.1 hN.2.2 hN.1

theorem horizon_left_actual_zerilli_ell_two_nonzero :
    ∃ (X : ℝ) (s : ℂ), s ∈ complexHorizonDomain (physicalZerilli 2) ∧ HorizonNonresonant (-s) ∧
      horizonUpperReflectedSplit (physicalZerilliExpansion 2 (by norm_num)) s X X ≠ 0 := by
  obtain ⟨N,hN⟩ := ((physical_zerilli_source_residues_eventually_nonzero (by norm_num : (0:ℝ)<2)).and
    (horizon_upper_pia_eventually_above_mass (physicalZerilli 2))).exists
  exact horizon_left_nonzero_from_actual_residue (physicalZerilliExpansion 2 (by norm_num))
    (physical_zerilli_integrable (by norm_num)) N hN.2.1 hN.2.2 hN.1

theorem horizon_left_actual_rw_front_known :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftDirectDensity (physicalRWExpansion 6) n 0 (-1) (-1) θ) atTop (𝓝 (π/2:ℂ)) := by
  simpa using horizon_rw_left_direct_front 6 (by norm_num) (-1) (-1) (by norm_num)

theorem horizon_left_actual_rw_front_not_zero :
    ¬Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftDirectDensity (physicalRWExpansion 6) n 0 (-1) (-1) θ) atTop (𝓝 0) := by
  intro h
  have he := tendsto_nhds_unique horizon_left_actual_rw_front_known h
  have hr := congrArg Complex.re he
  norm_num at hr
  linarith [Real.pi_pos]

end RWZ
