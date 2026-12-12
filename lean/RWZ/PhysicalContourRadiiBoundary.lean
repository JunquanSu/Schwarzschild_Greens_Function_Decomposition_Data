import RWZ.PhysicalContourRadiiChoice

namespace RWZ.PhysicalContourRadii
open Set Filter Metric Complex Real ExteriorJost FrequencyContourMeromorphic
open scoped Topology

/-- Chosen signed coordinate lines contain no actual strict-bank full-W
zero. BOTH physical parities and BOTH banks were retained in the choice. -/
theorem actual_W_nonzero_on_level (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ x : ℝ} (hσ : σ=1 ∨ σ= -1) (hx : x∉badLevels ell hell)
    {s : ℂ} (hs : s∈rayDampingDomain σ)
    (hline : (Complex.I*s).re=x ∨ (Complex.I*s).im=x) :
    ContinuedUP.fullW p ell hell σ s≠0 := by
  intro hW
  have hp := actual_strict_zero_retained p ell hell hσ hs hW
  have hg := (actual_good_properties ell hell hx).2 _ hp
  rcases hline with hre|him
  · exact hg.1 hre
  · exact hg.2.1 him

theorem actual_W_nonzero_on_absolute_level (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ R : ℝ} (hσ : σ=1 ∨ σ= -1) (hR : R∉badLevels ell hell)
    {s : ℂ} (hs : s∈rayDampingDomain σ)
    (hline : |(Complex.I*s).re|=R ∨ |(Complex.I*s).im|=R) :
    ContinuedUP.fullW p ell hell σ s≠0 := by
  intro hW
  have hp := actual_strict_zero_retained p ell hell hσ hs hW
  have hg := (actual_good_properties ell hell hR).2 _ hp
  rcases hline with hre|him
  · exact hg.2.2.1 hre
  · exact hg.2.2.2 him

/-- Conservative actual cut exclusions are also avoided, including ALL
horizon lattice centers and the genuine polar AS pole. -/
theorem actual_cut_radius_avoids (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ R : ℝ} (hσ : σ=1 ∨ σ= -1) (hR : R∉badLevels ell hell) :
    R∉possibleCutPoles p ell hell σ := by
  intro hp
  have hk := actual_cut_possible_retained p ell hell hσ hp
  have hg := (actual_good_properties ell hell hR).2 _ hk
  have hp0 : 0<R := hp.1
  apply hg.2.2.2
  simp [Complex.mul_im,abs_of_pos hp0]

/-- A positive selected radius avoids both signs of BOTH Cartesian
coordinates of every actual possible pole. No norm/clearance estimate. -/
theorem actual_rectangle_boundary_clear (ell : ℕ) (hell : 2≤ell) {R : ℝ}
    (hRp : 0<R) (hR : R∉badLevels ell hell) : ∀ z∈allPossible ell hell,
      z.re≠R ∧ z.re≠ -R ∧ z.im≠R ∧ z.im≠ -R := by
  intro z hz
  have hg := (actual_good_properties ell hell hR).2 z hz
  refine ⟨hg.1,?_,hg.2.1,?_⟩
  · intro he
    exact hg.2.2.1 (by rw [he,abs_neg,abs_of_pos hRp])
  · intro he
    exact hg.2.2.2 (by rw [he,abs_neg,abs_of_pos hRp])

/-- Final actual source-independent grid choice: ANY open interval,
ANY finite used levels, no desired W/radius premise, no classification
of the retained finite poles. -/
theorem actual_grid_level (ell : ℕ) (hell : 2≤ell) {a b : ℝ} (hab : a<b)
    (used : Finset ℝ) : ∃ x ∈ Ioo a b,x∉used ∧ x≠0 ∧ x∉badLevels ell hell ∧
      (∀ z∈allPossible ell hell,z.re≠x ∧ z.im≠x ∧ |z.re|≠x ∧ |z.im|≠x) := by
  obtain ⟨x,hxab,hgood,hfresh⟩ := actual_good_between ell hell hab used
  exact ⟨x,hxab,hfresh,(actual_good_properties ell hell hgood).1,hgood,
    (actual_good_properties ell hell hgood).2⟩

end RWZ.PhysicalContourRadii
