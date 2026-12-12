import RWZ.NonASStripIncidenceBoundary
import RWZ.NonASStripIncidencePhase

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex OriginRadialLog
open scoped Topology ComplexConjugate

/-- Actual non-AS positive horizon-lattice source incidence. The entire
Delta-zero test has been discharged by the actual strip/source dictionary,
actual two-bank continuation, exact origin logarithmic jump, and actual
negative-radial energy exclusion. No desired matching, incidence bound,
Wronskian nonzero, asymptotic, or cut-strength premise is supplied. -/
theorem actual_axial_plus_reducedW_nonzero (ell : ℕ) (hell : 2≤ell) {N : ℕ}
    (hN : 0<N) (hAS : N≠removableASIndex ell) :
    HorizonCutCancellation.reducedW .axial ell hell 1 N≠0 := by
  intro hD
  obtain ⟨δ,hδ,a,b,hb,hcharts⟩ := actual_origin_two_chart_coordinates
    (show 0≤multipoleL ell by linarith [multipole_L_bound ell hell]) hN
  obtain ⟨η,hη,heigen⟩ := actual_nonAS_regular_eigenline ell hell hN hAS
  let r : ℝ := min δ (min η 1)/2
  have hm : 0<min δ (min η 1) := lt_min hδ (lt_min hη zero_lt_one)
  have hr : 0<r := half_pos hm
  have hrδ : r<δ := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hrη : r<η := lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr1 : r<1 := lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu := actual_model_boundary_rows ell hell hN true
    (actual_both_Delta_zero_of_plus_zero ell hell hN hD true) hr hr1 hrδ a b
    (hcharts true).1 (hcharts true).2.1 (hcharts true).2.2.1 (hcharts true).2.2.2
  have hl := actual_model_boundary_rows ell hell hN false
    (actual_both_Delta_zero_of_plus_zero ell hell hN hD false) hr hr1 hrδ a b
    (hcharts false).1 (hcharts false).2.1 (hcharts false).2.2.1 (hcharts false).2.2.2
  have hp := actual_source_boundary_phase (multipoleL ell) N r
  have hv : coefficient ell hell N true*modelValue (multipoleL ell) N true a b (r:ℂ)=
      (-1:ℂ)^N*(coefficient ell hell N false*modelValue (multipoleL ell) N false a b (r:ℂ)) :=
    hu.1.trans (hp.1.trans (congrArg (fun z=>(-1:ℂ)^N*z) hl.1.symm))
  have hf : coefficient ell hell N true*modelFirst (multipoleL ell) N true a b (r:ℂ)=
      (-1:ℂ)^N*(coefficient ell hell N false*modelFirst (multipoleL ell) N false a b (r:ℂ)) :=
    hu.2.trans (hp.2.trans (congrArg (fun z=>(-1:ℂ)^N*z) hl.2.symm))
  have hw := scaled_rows_force_zero_determinant (actual_coefficient_nonzero ell hell hN true) hv hf
  have hrs : (r:ℂ)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  have hn : ‖(r:ℂ)‖<η := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrη
  apply hb
  apply (heigen (r:ℂ) hn hrs a b).mp
  simpa only [modelValue,modelFirst,localBranch,if_true,Bool.false_eq_true,if_false,nu] using hw

/-- BOTH actual NIA bank incidences, all positive lattice integers without
a high-frequency cutoff, except the explicitly excluded actual AS index. -/
theorem actual_axial_reducedW_nonzero (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) (hAS : N≠removableASIndex ell) :
    HorizonCutCancellation.reducedW .axial ell hell σ N≠0 := by
  rcases hσ with rfl|rfl
  · exact actual_axial_plus_reducedW_nonzero ell hell hN hAS
  · rw [actual_reducedW_conjugate ell hell hN]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (actual_axial_plus_reducedW_nonzero ell hell hN hAS)

end RWZ.NonASStripIncidence
