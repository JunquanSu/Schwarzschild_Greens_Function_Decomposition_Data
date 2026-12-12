import RWZ.NonLatticeCutPoleIncidenceActual
import RWZ.NonLatticeCutPoleParity
namespace RWZ.NonLatticeCutPole
open Complex

theorem actual_frequency_dictionary (v : ℝ) : RealRate.freq (2*v)=frequency v := by
  rw [RealRate.frequency_dictionary]
  congr 1
  ring

theorem actual_axial_plus_fullW_nonzero (ell : ℕ) (hell : 2≤ell) {v : ℝ}
    (hv : 0<v) (hn : NonLattice v) : ContinuedUP.fullW .axial ell hell 1 (frequency v)≠0 := by
  have h := RealRate.actual_axial_plus_fullW_nonzero ell hell (show 0<2*v by linarith)
    (show NonLattice ((2*v)/2) by simpa only [mul_div_cancel_left₀ v (by norm_num : (2:ℝ)≠0)] using hn)
  simpa only [actual_frequency_dictionary] using h

theorem actual_axial_fullW_nonzero (ell : ℕ) (hell : 2≤ell) {v : ℝ}
    (hv : 0<v) (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ContinuedUP.fullW .axial ell hell σ (frequency v)≠0 := by
  rcases hσ with rfl|rfl
  · exact actual_axial_plus_fullW_nonzero ell hell hv hn
  · rw [actual_fullW_conjugate .axial ell hell hv]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (actual_axial_plus_fullW_nonzero ell hell hv hn)

/-- Actual ordinary source W is nonzero on every nonlattice point of the
positive NIA, both physical banks and both parities, without a cutoff or
source/matching/nonzero-strength premise. This excludes genuine poles;
it does not assert vanishing reflection or cut density. -/
theorem actual_fullW_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) {v : ℝ}
    (hv : 0<v) (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ContinuedUP.fullW p ell hell σ (frequency v)≠0 := by
  cases p with
  | axial => exact actual_axial_fullW_nonzero ell hell hv hn hσ
  | polar =>
    rw [actual_fullW_cut_parity ell hell hv hn hσ]
    exact actual_axial_fullW_nonzero ell hell hv hn hσ
end RWZ.NonLatticeCutPole
