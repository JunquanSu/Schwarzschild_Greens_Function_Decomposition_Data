import RWZ.GreenKernelHorizonSplitResidue
import RWZ.HorizonHattedLatticeControls
import RWZ.SpecialFrequencyMiracle
import RWZ.PhysicalMass

namespace RWZ.GreenKernel.HorizonSplit.Controls
open Set Filter MeasureTheory
open scoped Topology

theorem ell_two_N1_below_old_mass :
    ¬ potentialMass (physicalPotential .axial 2) < (1:ℝ)/2 := by
  rw [physical_potential_mass .axial 2 (by decide)]
  norm_num [multipoleL]

theorem ell_two_N1_actual_cancellation (X Y : ℝ) :
    AnalyticAt ℂ (fun s => horizonUpperQuotient (physicalPotential .axial 2) s X Y) (1/2:ℂ) ∧
    Tendsto (fun k : ℂ => (k-Complex.I*(1/2:ℂ))*
      (horizonDirectSplitK (horizonUpperModesExpansion .axial 2 (by decide)) k X Y+
        horizonUpperReflectedSplitK (horizonUpperModesExpansion .axial 2 (by decide)) k X Y))
      (𝓝[≠] (Complex.I*(1/2:ℂ))) (𝓝 0) := by
  simpa only [Nat.cast_one] using physical_all_N_cancellation .axial 2 (by decide) 1 (by decide) X Y

/-- A true physical nonzero residue at N=1, at a point supplied by the
actual canonical unit boundary. No global zero-free wave is assumed. -/
theorem first_residue_nonzero_somewhere :
    ∃ X : ℝ, horizonDirectResidue (horizonUpperModesExpansion .axial 2 (by decide)) 1 X X ≠ 0 := by
  let d := horizonUpperModesExpansion .axial 2 (by decide)
  have hu := (canonical_horizon_unit_state d (1/2:ℂ) (by norm_num)).1
  obtain ⟨X,hX⟩ := (hu.eventually_ne one_ne_zero).exists
  have hH : canonicalHorizon d (1/2:ℂ) X ≠ 0 := by
    intro he
    simp only [he,zero_div] at hX
    exact hX rfl
  have hc : physicalSourceResidue d.w 1 ≠ 0 := by
    change physicalSourceResidue (physicalRWCoeff (multipoleL 2)) 1 ≠ 0
    rw [show multipoleL 2 = 6 by norm_num [multipoleL],horizon_hatted_rw_first_source_residue]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  refine ⟨X,?_⟩
  change horizonDirectResidue d 1 X X ≠ 0
  unfold horizonDirectResidue
  simp only [Nat.cast_one,div_one]
  exact mul_ne_zero (mul_ne_zero hc hH) hH

/-- Strict rejection of sign, factor two and k-Jacobian corruptions on the
same actual physical N=1 residue. -/
theorem wrong_sign_factor_Jacobian_rejected :
    ∃ X : ℝ,
      (¬Tendsto (fun s : ℂ => (s-(1/2:ℂ))*
        horizonUpperReflectedSplit (horizonUpperModesExpansion .axial 2 (by decide)) s X X)
        (𝓝[≠] (1/2:ℂ))
        (𝓝 (horizonDirectResidue (horizonUpperModesExpansion .axial 2 (by decide)) 1 X X))) ∧
      (¬Tendsto (fun s : ℂ => (s-(1/2:ℂ))*
        horizonUpperReflectedSplit (horizonUpperModesExpansion .axial 2 (by decide)) s X X)
        (𝓝[≠] (1/2:ℂ))
        (𝓝 (-2*horizonDirectResidue (horizonUpperModesExpansion .axial 2 (by decide)) 1 X X))) ∧
      (¬Tendsto (fun k : ℂ => (k-Complex.I*(1/2:ℂ))*
        horizonUpperReflectedSplitK (horizonUpperModesExpansion .axial 2 (by decide)) k X X)
        (𝓝[≠] (Complex.I*(1/2:ℂ)))
        (𝓝 (Complex.I*horizonDirectResidue (horizonUpperModesExpansion .axial 2 (by decide)) 1 X X))) := by
  obtain ⟨X,hR⟩ := first_residue_nonzero_somewhere
  have hh := physical_all_N_residues .axial 2 (by decide) 1 (by decide) X X
  simp only [Nat.cast_one] at hh
  refine ⟨X,?_,?_,?_⟩
  · intro h
    have he := tendsto_nhds_unique hh.1 h
    apply hR
    linear_combination -(1/2:ℂ)*he
  · intro h
    have he := tendsto_nhds_unique hh.1 h
    apply hR
    linear_combination he
  · intro h
    have he := tendsto_nhds_unique hh.2 h
    apply mul_ne_zero Complex.I_ne_zero hR
    linear_combination -(1/2:ℂ)*he

theorem RW_N8_direct_zero (X Y : ℝ) : horizonDirectResidue (physicalRWExpansion 6) 8 X Y = 0 := by
  unfold horizonDirectResidue
  change physicalSourceResidue (physicalRWCoeff 6) 8/(8:ℂ)*
    canonicalHorizon (physicalRWExpansion 6) ((8:ℂ)/2) X*
    canonicalHorizon (physicalRWExpansion 6) ((8:ℂ)/2) Y = 0
  rw [miracle_ell_two_N8.2]
  simp

/-- Zero weighted residue at the physical RW N=8 point; no simple-pole or
assigned resonant-point value assertion follows or is made here. -/
theorem RW_N8_reflected_zero_limit (X Y : ℝ) :
    Tendsto (fun s : ℂ => (s-(8:ℂ)/2)*horizonUpperReflectedSplit (physicalRWExpansion 6) s X Y)
      (𝓝[≠] ((8:ℂ)/2)) (𝓝 0) := by
  have hh := pia_reflected_residue (physicalRWExpansion 6) (physical_rw_integrable (by norm_num))
    (fun X => (physical_rw_positive (by norm_num) X).le) 8 (by decide) X Y
  simpa only [RW_N8_direct_zero,neg_zero] using hh

theorem RW_N8_nonzero_residue_rejected (X Y : ℝ) {r : ℂ} (hr : r ≠ 0) :
    ¬Tendsto (fun s : ℂ => (s-(8:ℂ)/2)*horizonUpperReflectedSplit (physicalRWExpansion 6) s X Y)
      (𝓝[≠] ((8:ℂ)/2)) (𝓝 r) := by
  intro h
  exact hr (tendsto_nhds_unique h (RW_N8_reflected_zero_limit X Y))

end RWZ.GreenKernel.HorizonSplit.Controls

#print axioms RWZ.GreenKernel.HorizonSplit.Controls.ell_two_N1_actual_cancellation
#print axioms RWZ.GreenKernel.HorizonSplit.Controls.wrong_sign_factor_Jacobian_rejected
#print axioms RWZ.GreenKernel.HorizonSplit.Controls.RW_N8_reflected_zero_limit
