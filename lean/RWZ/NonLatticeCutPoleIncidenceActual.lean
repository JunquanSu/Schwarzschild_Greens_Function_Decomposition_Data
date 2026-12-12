import RWZ.NonLatticeCutPoleIncidenceEigenline
namespace RWZ.NonLatticeCutPole.RealRate
open Set Filter Metric Complex OriginRadialLog NonASStripIncidence
open scoped Topology ComplexConjugate

theorem actual_both_zero (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    (hW : ContinuedUP.fullW .axial ell hell 1 (freq β)=0) (upper : Bool) :
    ContinuedUP.fullW .axial ell hell (NegativeRadialCharts.sign upper) (freq β)=0 := by
  rw [frequency_dictionary] at hW ⊢
  exact actual_both_fullW_zero_of_plus_zero .axial ell hell
    (show 0<β/2 by linarith) hW (NegativeRadialCharts.sign_cases upper)

theorem actual_axial_plus_fullW_nonzero (ell : ℕ) (hell : 2≤ell) {β : ℝ}
    (hN : 0<β) (hnl : NonLattice (β/2)) :
    ContinuedUP.fullW .axial ell hell 1 (freq β)≠0 := by
  intro hD
  obtain ⟨δ,hδ,a,b,hb,hcharts⟩ := actual_origin_two_chart_coordinates
    (show 0≤multipoleL ell by linarith [multipole_L_bound ell hell]) hN
  obtain ⟨η,hη,heigen⟩ := actual_generic_regular_eigenline ell hell hN hnl
  let r : ℝ := min δ (min η 1)/2
  have hm : 0<min δ (min η 1) := lt_min hδ (lt_min hη zero_lt_one)
  have hr : 0<r := half_pos hm
  have hrδ : r<δ := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hrη : r<η := lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr1 : r<1 := lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu := actual_model_boundary_rows ell hell hN hnl true
    (actual_both_zero ell hell hN hD true) hr hr1 hrδ a b
    (hcharts true).1 (hcharts true).2.1 (hcharts true).2.2.1 (hcharts true).2.2.2
  have hl := actual_model_boundary_rows ell hell hN hnl false
    (actual_both_zero ell hell hN hD false) hr hr1 hrδ a b
    (hcharts false).1 (hcharts false).2.1 (hcharts false).2.2.1 (hcharts false).2.2.2
  have hp := actual_source_boundary_phase (multipoleL ell) β r
  have hv : coefficient ell hell β true*modelValue (multipoleL ell) β true a b (r:ℂ)=
      horizonFloquetMultiplier (freq β)*(coefficient ell hell β false*modelValue (multipoleL ell) β false a b (r:ℂ)) :=
    hu.1.trans (hp.1.trans (congrArg (fun z=>horizonFloquetMultiplier (freq β)*z) hl.1.symm))
  have hf : coefficient ell hell β true*modelFirst (multipoleL ell) β true a b (r:ℂ)=
      horizonFloquetMultiplier (freq β)*(coefficient ell hell β false*modelFirst (multipoleL ell) β false a b (r:ℂ)) :=
    hu.2.trans (hp.2.trans (congrArg (fun z=>horizonFloquetMultiplier (freq β)*z) hl.2.symm))
  have hw := scaled_rows_force_zero_determinant (coefficient_nonzero ell hell hN hnl true hD) hv hf
  have hrs : (r:ℂ)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  have hn : ‖(r:ℂ)‖<η := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrη
  apply hb
  apply (heigen (r:ℂ) hn hrs a b).mp
  simpa only [modelValue,modelFirst,localBranch,if_true,Bool.false_eq_true,if_false,nu] using hw


end RWZ.NonLatticeCutPole.RealRate
