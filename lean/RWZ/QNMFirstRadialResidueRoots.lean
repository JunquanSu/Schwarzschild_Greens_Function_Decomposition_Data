import RWZ.QNMFirstRadialResidueNegative

namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Actual normalized UP BOTH rows at the EXISTING physical selected
roots, all fixed nonzero real X. The positive side consumes the actual
closed-bank unit amplitude. The negative side consumes the whole-disk
Hhat/Bhat estimate and only then uses the exact actual root connection. -/
theorem actual_root_profiles (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖rootState ell hell n X-profileState ell (realCenter n) (sPole ell hell n) X‖≤C/realCenter n := by
  obtain ⟨Nr,Cr,_hCr,hroots⟩ := actual_physical_qnm_zeros ell hell
  by_cases hx : 0<X
  · obtain ⟨Rx,C,hRx,hC,hxrate⟩ := QNMSharpRadial.actual_positive_physical_ready ell hell width_pos hx
    obtain ⟨Ni,hcut⟩ := index_cutoff ell Rx 1
    refine ⟨max Nr Ni,C,hC,?_⟩
    intro n hn
    have hf := hroots n ((le_max_left _ _).trans hn)
    have hRxR := (hcut n ((le_max_right _ _).trans hn)).1
    have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
      simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using center_disk_contained n _ hf.mem_disk
    have he := hxrate (realCenter n) hRxR _ hs (center_disk_plus_bank n _ hf.mem_disk).2.2.1.le
    simpa only [rootState,abs_of_pos hx,profileState,if_pos hx] using he
  · have hxneg : X<0 := lt_of_le_of_ne (le_of_not_gt hx) hX
    obtain ⟨Rx,C,_hRx,hC,hxrate⟩ := actual_negative_mode_disk_ready ell hell width_pos hxneg
    obtain ⟨Ni,hcut⟩ := index_cutoff ell Rx 1
    refine ⟨max Nr Ni,C,hC,?_⟩
    intro n hn
    have hf := hroots n ((le_max_left _ _).trans hn)
    have hRxR := (hcut n ((le_max_right _ _).trans hn)).1
    have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
      simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using center_disk_contained n _ hf.mem_disk
    obtain ⟨hB,he⟩ := (hxrate (realCenter n) hRxR).2 _ hs
    rw [QNMResidueAllPositions.selected_mode_dictionary ell hell n hf hB X] at he
    simpa only [rootState,profileState,if_neg hx] using he

/-- First projection is the literal actual normalized outgoing value. -/
theorem actual_root_profile_values (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖(rootState ell hell n X).1-profileValue ell (realCenter n) (sPole ell hell n) X‖≤C/realCenter n := by
  obtain ⟨N0,C,hC,hb⟩ := actual_root_profiles ell hell hX
  refine ⟨N0,C,hC,fun n hn=>?_⟩
  have he := (norm_fst_le (rootState ell hell n X-profileState ell (realCenter n) (sPole ell hell n) X)).trans (hb n hn)
  simpa only [Prod.fst_sub,profileState_first] using he

/-- The SAME frozen normalized residue, with no model-center replacement.
This exact algebraic identity uses actual selected UP values and actual E. -/
theorem normalized_source_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) :
    QNMResidueAllPositions.normalizedResidue ell hell n X Y=
      -excitation ell hell (sPole ell hell n)*(rootState ell hell n X).1*(rootState ell hell n Y).1 := by
  simp only [QNMResidueAllPositions.normalizedResidue,residueValue,rootState,
    Prod.smul_fst,Prod.fst,smul_eq_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

end RWZ.QNMFirstRadialResidue
