import RWZ.NonLatticeCutPoleGreen
namespace RWZ.NonLatticeCutPole
open Set Filter Complex FrequencyContourMeromorphic
open scoped Topology

/-- Together with the frozen ALL-integer source classification, this new
ordinary nonlattice result leaves ONLY the AS location as a possible
positive-cut family pole. It does not remove the known polar AS pole. -/
theorem actual_positive_cut_pole_only_AS (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hp : IsCutPole p ell hell σ v) : v=darbouxGamma (multipoleL ell) := by
  by_cases hn : NonLattice v
  · exact False.elim (actual_not_IsCutPole p ell hell hv hn hσ hp)
  · unfold NonLattice at hn
    push_neg at hn
    obtain ⟨N,hN⟩ := hn
    have hpos : 0<N := by exact_mod_cast (show (0:ℝ)<(N:ℝ) by linarith)
    have he : v=(N:ℝ)/2 := by linarith
    have hAS := NonASStripIncidence.actual_lattice_pole_only_AS p ell hell hσ hpos (by simpa only [←he] using hp)
    rw [hAS] at he
    linarith [removable_as_index_frequency ell]

theorem actual_positive_nonAS_not_cut_pole (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hne : v≠darbouxGamma (multipoleL ell)) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ¬IsCutPole p ell hell σ v := fun hp=>hne (actual_positive_cut_pole_only_AS p ell hell hv hσ hp)

/-- A real analytic EXTENSION exists for every positive non-AS cut center,
all finite spatial pairs, with literal punctured actual-germ equality.
At integer centers this uses the correctly filled frozen quotient; the
unfilled assigned center is never silently called analytic. -/
theorem actual_positive_nonAS_green_extension (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hne : v≠darbouxGamma (multipoleL ell)) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    ∃G : ℂ→ℂ,AnalyticAt ℂ G (frequency v) ∧
      G =ᶠ[𝓝[≠] (frequency v)] (fun s=>germGreen p ell hell σ s X Y) := by
  by_cases hn : NonLattice v
  · exact ⟨_,actual_green_germ_analytic p ell hell hv hn hσ X Y,Filter.EventuallyEq.rfl⟩
  · unfold NonLattice at hn
    push_neg at hn
    obtain ⟨N,hN⟩ := hn
    have hpos : 0<N := by exact_mod_cast (show (0:ℝ)<(N:ℝ) by linarith)
    have he : v=(N:ℝ)/2 := by linarith
    have hAS : N≠removableASIndex ell := by
      intro hh
      apply hne
      rw [he,hh]
      linarith [removable_as_index_frequency ell]
    have hcoord : frequency v=HorizonCutCancellation.latticePoint N := by
      unfold frequency HorizonCutCancellation.latticePoint
      rw [he,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]
      ring
    refine ⟨fun s=>HorizonCutCancellation.clearedKernel p ell hell σ N s X Y,?_⟩
    rw [hcoord]
    exact NonASStripIncidence.actual_nonAS_green_extension p ell hell hσ hpos hAS X Y
end RWZ.NonLatticeCutPole
