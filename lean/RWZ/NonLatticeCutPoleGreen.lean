import RWZ.NonLatticeCutPoleActual
import RWZ.FrequencyContourMeromorphicPoles
namespace RWZ.NonLatticeCutPole
open Set Filter Complex FrequencyContourMeromorphic
open scoped Topology

theorem actual_lattice_factor_nonzero {v : ℝ} (hv : 0<v) (hn : NonLattice v) :
    latticeFactor (frequency v)≠0 := by
  intro hz
  change latticeFactor (-(v:ℂ))=0 at hz
  rw [lattice_factor_cut] at hz
  have hs : Real.sin (2*Real.pi*(-v))=0 := Complex.ofReal_injective hz
  obtain ⟨N,_,he⟩ := negative_sine_lattice hv hs
  have hr := congrArg Complex.re he
  simp only [Complex.neg_re,Complex.ofReal_re,Complex.div_ofNat_re,Complex.natCast_re] at hr
  exact hn N (by linarith)

/-- Conservative FCM ordinary candidates are absent off the horizon lattice.
This is common to every source and observer; no numerator assumption. -/
theorem actual_not_possible_cut_pole (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    v∉possibleCutPoles p ell hell σ := by
  rintro ⟨_,hl|hw⟩
  · exact actual_lattice_factor_nonzero hv hn hl
  · exact actual_fullW_nonzero p ell hell hv hn hσ hw

theorem actual_green_germ_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    AnalyticAt ℂ (fun s=>germGreen p ell hell σ s X Y) (frequency v) :=
  actual_green_analytic_off_exclusions p ell hell hσ hv
    (actual_not_possible_cut_pole p ell hell hv hn hσ) X Y

theorem actual_not_IsCutPole (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ¬IsCutPole p ell hell σ v := by
  intro hp
  exact actual_not_possible_cut_pole p ell hell hv hn hσ
    (actual_pole_retained p ell hell hσ hv hp)
end RWZ.NonLatticeCutPole
