import RWZ.SpecialFrequencyCO
import RWZ.ContinuedUPKernel
import RWZ.HorizonDiskBoundsAnalytic

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def fullKernelSelectedState (X : ℝ) : RadialState :=
  physicalRadialPropagator (physicalRW 6) (-4)
    (horizonExpansionAnchor (physicalRWExpansion 6)) X
    (selectionLocalState (physicalRWCoeff 6) 8
      (horizonExpansionAnchor (physicalRWExpansion 6)))

theorem full_kernel_selected_state (X : ℝ) :
    fullKernelSelectedState X = (chFiniteField 6 8 X,deriv (chFiniteField 6 8) X) := by
  have hf : (fun Y => (fullKernelSelectedState Y).1) = chFiniteField 6 8 := by
    funext Y
    have hh := selection_actual_rw_horizon_value (by norm_num : (6:ℝ) ≤ 6) 8
      (by norm_num) (by norm_num [darbouxGamma]) Y
    convert hh.symm using 1 <;> norm_num [chFiniteField,fullKernelSelectedState]
  have hd := (physical_radial_propagator_derivative (physical_rw_continuous 6) (-4)
    (horizonExpansionAnchor (physicalRWExpansion 6)) X
    (selectionLocalState (physicalRWCoeff 6) 8
      (horizonExpansionAnchor (physicalRWExpansion 6)))).fst
  change HasDerivAt (fun Y => (fullKernelSelectedState Y).1) (fullKernelSelectedState X).2 X at hd
  rw [hf] at hd
  exact Prod.ext (congrFun hf X) hd.deriv.symm

theorem full_kernel_incoming_rw (s : ℂ) :
    (ContinuedUP.incoming .axial 2 (by norm_num) s).value = physicalRWCanonicalHorizon 6 s := by
  change canonicalHorizon (physicalRWExpansion (multipoleL 2)) s = _
  norm_num [multipoleL]
  rfl

theorem full_kernel_incoming_rw_state (s : ℂ) (X : ℝ) :
    ((ContinuedUP.incoming .axial 2 (by norm_num) s).value X,
      deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value X) =
      canonicalHorizonState (physicalRWExpansion 6) s X := by
  rw [full_kernel_incoming_rw]
  have hd := (continued_horizon_derivative (physical_rw_continuous 6) (physicalRWCoeff 6)
    (horizonExpansionAnchor (physicalRWExpansion 6)) s X).deriv
  exact Prod.ext rfl hd

/-- BOTH actual canonical horizon rows have the selected finite limit. Raw
values assigned to the resonant recurrence play no part in this statement. -/
theorem full_kernel_rw_incoming_state_limit (X : ℝ) :
    Tendsto (fun s => ((ContinuedUP.incoming .axial 2 (by norm_num) s).value X,
      deriv (ContinuedUP.incoming .axial 2 (by norm_num) s).value X))
      (𝓝[≠] (-4:ℂ)) (𝓝 (chFiniteField 6 8 X,deriv (chFiniteField 6 8) X)) := by
  let d := physicalRWExpansion 6
  have ht := selection_continued_state_limit d.continuous d.w 8 d.zero (by norm_num)
    (miracle_actual_rw_obstruction_zero (by norm_num : (6:ℝ) ≤ 6) 8
      (by norm_num) (by norm_num [darbouxGamma])).1 d.C_pos d.R_pos d.bound
    (horizonExpansionAnchor d)
    (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X
  norm_num only [Nat.cast_ofNat] at ht
  change Tendsto (fun s => canonicalHorizonState d s X) _ (𝓝 (fullKernelSelectedState X)) at ht
  rw [full_kernel_selected_state X] at ht
  simpa only [full_kernel_incoming_rw_state] using ht

end RWZ
#print axioms RWZ.full_kernel_rw_incoming_state_limit
