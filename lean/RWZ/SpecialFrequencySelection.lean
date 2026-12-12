import RWZ.SpecialFrequencySelectionSeries

/-!
Actual RW consumers of finite resonant selection and selected Taylor/state
propagation. All zero residues, source bounds and canonical family inputs are
discharged from existing constructions. No CH value or seed identification
is assumed or asserted.
-/

namespace RWZ
open Filter
open scoped Topology

theorem selection_actual_rw_resonant_coefficient {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    selectionCoeff (physicalRWCoeff L) N N =
      deriv (physicalFrobeniusNumerator (physicalRWCoeff L) N) (-(N:ℂ)/2)/(2*(N:ℂ)) :=
  selection_resonant_finite_value _ N hN (miracle_actual_rw_obstruction_zero hL N hN hfreq).1

theorem selection_actual_rw_explicit_prefix {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    selectionCoeff (physicalRWCoeff L) N N =
      (∑ j ∈ Finset.Ico 1 N, physicalRWCoeff L (N-j)*
        selectionPrefixDerivative (physicalRWCoeff L) N j)/(2*(N:ℂ)) :=
  selection_resonant_finite_prefix_formula _ N hN (miracle_actual_rw_obstruction_zero hL N hN hfreq).1

theorem selection_actual_rw_coefficient_limit {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    Tendsto (fun s => physicalFrobeniusCoeff (physicalRWCoeff L) s N)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (deriv (physicalFrobeniusNumerator (physicalRWCoeff L) N) (-(N:ℂ)/2)/(2*(N:ℂ)))) := by
  rw [←selection_actual_rw_resonant_coefficient hL N hN hfreq]
  exact selection_all_coefficient_limit _ N (physical_rw_coeff_zero L) hN
    (miracle_actual_rw_obstruction_zero hL N hN hfreq).1 N

/-- The whole canonical finite germ is selected by the convergent Taylor
state with the derived resonant coefficient, followed by actual propagation.
This is not an identification with a CH/IN basis coefficient or the AS seed. -/
theorem selection_actual_rw_horizon_value {L : ℝ} (hL : 6 ≤ L)
    (N : ℕ) (hN : 0 < N) (hfreq : (N:ℝ) = 2*darbouxGamma L) (X : ℝ) :
    physicalRWLowerASGerm L N X (-(N:ℂ)/2) =
      (physicalRadialPropagator (physicalRW L) (-(N:ℂ)/2)
        (horizonExpansionAnchor (physicalRWExpansion L)) X
        (selectionLocalState (physicalRWCoeff L) N
          (horizonExpansionAnchor (physicalRWExpansion L)))).1 := by
  let d := physicalRWExpansion L
  have ht := selection_continued_state_limit d.continuous d.w N d.zero hN
    (miracle_actual_rw_obstruction_zero hL N hN hfreq).1 d.C_pos d.R_pos d.bound
    (horizonExpansionAnchor d)
    (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X
  have hf := (continuous_fst.tendsto _).comp ht
  exact tendsto_nhds_unique (removable_actual_rw_germ_limit hL N hN hfreq X) hf

theorem selection_integer_ell_resonant_coefficient (ell : ℕ) (hell : 2 ≤ ell) :
    selectionCoeff (physicalRWCoeff (multipoleL ell)) (removableASIndex ell) (removableASIndex ell) =
      deriv (physicalFrobeniusNumerator (physicalRWCoeff (multipoleL ell)) (removableASIndex ell))
        (-(removableASIndex ell:ℂ)/2)/(2*(removableASIndex ell:ℂ)) :=
  selection_actual_rw_resonant_coefficient (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell)

theorem selection_integer_ell_horizon_value (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ) :
    physicalRWLowerASGerm (multipoleL ell) (removableASIndex ell) X (-(removableASIndex ell:ℂ)/2) =
      (physicalRadialPropagator (physicalRW (multipoleL ell)) (-(removableASIndex ell:ℂ)/2)
        (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))) X
        (selectionLocalState (physicalRWCoeff (multipoleL ell)) (removableASIndex ell)
          (horizonExpansionAnchor (physicalRWExpansion (multipoleL ell))))).1 :=
  selection_actual_rw_horizon_value (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell) X

theorem selection_ell_two_N8 :
    selectionCoeff (physicalRWCoeff 6) 8 8 =
      (∑ j ∈ Finset.Ico 1 8, physicalRWCoeff 6 (8-j)*
        selectionPrefixDerivative (physicalRWCoeff 6) 8 j)/16 := by
  convert selection_actual_rw_explicit_prefix (by norm_num : (6:ℝ) ≤ 6) 8
    (by norm_num) (by norm_num [darbouxGamma]) using 1 <;> norm_num

end RWZ
