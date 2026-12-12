import RWZ.ActualFiniteSpectralContourExclusions
import RWZ.PhysicalContourRadii

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex ExteriorJost FrequencyContourMeromorphic
open scoped Topology

theorem possible_in_radii (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hb : 0≤σ*k.re)
    (hp : PossiblePoint p ell hell σ k) : k∈PhysicalContourRadii.allPossible ell hell := by
  rcases hp with hz|⟨_,hc⟩
  · simp [hz,PhysicalContourRadii.allPossible]
  rcases hc with ⟨hr,hw⟩|⟨hr,hcut⟩
  · have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
    have hs : 0<σ*k.re := lt_of_le_of_ne hb (mul_ne_zero hσ0 hr).symm
    have hz := PhysicalContourRadii.actual_strict_zero_retained p ell hell hσ
      ((physical_bank_dictionary σ k).mpr hs) hw
    have he : I*(-I*k)=k := by rw [←mul_assoc]; simp
    rwa [he] at hz
  · have h := PhysicalContourRadii.actual_cut_possible_retained p ell hell hσ hcut
    have he : -I*((-k.im:ℝ):ℂ)=k := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
    rwa [he] at h

theorem all_possible_in_radii (ell : ℕ) (hell : 2≤ell) {k : ℂ}
    (hk : AllPossible ell hell k) : k∈PhysicalContourRadii.allPossible ell hell := by
  rcases hk with h1|h2|h3|h4
  · exact possible_in_radii .axial ell hell (Or.inl rfl) h1.1 h1.2
  · exact possible_in_radii .axial ell hell (Or.inr rfl) h2.1 h2.2
  · exact possible_in_radii .polar ell hell (Or.inl rfl) h3.1 h3.2
  · exact possible_in_radii .polar ell hell (Or.inr rfl) h4.1 h4.2

theorem possible_not_upper (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {k : ℂ} (hi : 0<k.im) : ¬PossiblePoint p ell hell σ k := by
  rintro (he|⟨hlo,_⟩)
  · simp [he] at hi
  · linarith

theorem all_possible_not_upper (ell : ℕ) (hell : 2≤ell) {k : ℂ} (hi : 0<k.im) :
    ¬AllPossible ell hell k := by
  rintro (h1|h2|h3|h4)
  · exact possible_not_upper .axial ell hell 1 hi h1.2
  · exact possible_not_upper .axial ell hell (-1) hi h2.2
  · exact possible_not_upper .polar ell hell 1 hi h3.2
  · exact possible_not_upper .polar ell hell (-1) hi h4.2

/-- Actual admissible R plus the automatic finite set put EVERY retained
possible point strictly inside the outer Bromwich rectangle. No desired
nonzero-W or analytic clearance assumption is supplied. -/
theorem actual_finite_set_inside (ell : ℕ) (hell : 2≤ell)
    {ε R c : ℝ} (hR0 : 0<R) (hc : 0<c) (hR : R∉PhysicalContourRadii.badLevels ell hell)
    {F : Finset ℂ} (hF : ∀ k : ℂ, k∈F ↔ k∈outerBox R c ∧ k∉originBox ε ∧ AllPossible ell hell k) :
    ∀ k∈F, |k.re|<R ∧ -R<k.im ∧ k.im<c := by
  intro k hk
  have hf := (hF k).mp hk
  have hp := all_possible_in_radii ell hell hf.2.2
  have hbound := PhysicalContourRadii.actual_rectangle_boundary_clear ell hell hR0 hR k hp
  have habs := (PhysicalContourRadii.actual_good_properties ell hell hR).2 k hp
  refine ⟨lt_of_le_of_ne (abs_le.mpr hf.1.1) habs.2.2.1,
    lt_of_le_of_ne hf.1.2.1 hbound.2.2.2.symm,?_⟩
  apply lt_of_le_of_ne hf.1.2.2
  intro he
  exact all_possible_not_upper ell hell (by rw [he]; exact hc) hf.2.2

end RWZ.ActualFiniteSpectralContour
