import RWZ.SpectralContourCompletionRectangleRegularity

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ExteriorJost ActualFiniteSpectralContour FrequencyContourMeromorphic
open scoped Topology

theorem rectangle_both_parity_W (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ,1≤A ∧ ∀ (n : ℕ),A≤goodRadius n → ∀ (p : Parity) (σ : ℝ) (k : ℂ),
      (σ=1 ∨ σ= -1) → k.im≤0 → 0≤σ*k.re →
      (|k.re|=goodRadius n ∨ k.im= -goodRadius n) → ContinuedUP.fullW p ell hell σ (-I*k)≠0 := by
  obtain ⟨_,Ax,_,hAx,hx⟩ := rectangle_full_green_bound .axial ell hell
  obtain ⟨_,Az,_,_,hz⟩ := rectangle_full_green_bound .polar ell hell
  refine ⟨max Ax Az,hAx.trans (le_max_left _ _),?_⟩
  intro n hn p σ k hσ hi hr hside
  cases p with
  | axial => exact (hx n σ k hσ hi hr hside ((le_max_left _ _).trans hn) 0 0).1
  | polar => exact (hz n σ k hσ hi hr hside ((le_max_right _ _).trans hn) 0 0).1

/-- The explicit shifted radii really avoid ALL signed Cartesian bad
levels, not merely poles lying on a single circle or inside one box. -/
theorem actual_good_rectangle_radii (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ,1≤A ∧ ∀ n : ℕ,A≤goodRadius n →
      goodRadius n∉PhysicalContourRadii.badLevels ell hell := by
  obtain ⟨A,hA,hW⟩ := rectangle_both_parity_W ell hell
  refine ⟨A,hA,?_⟩
  intro n hn
  have hR := good_radius_positive n
  have hcut (p : Parity) (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      goodRadius n∉possibleCutPoles p ell hell σ := by
    have hw := hW n hn p σ (-I*(goodRadius n:ℂ)) hσ
      (by simp [Complex.mul_im];linarith) (by simp [Complex.mul_re])
      (Or.inr (by simp [Complex.mul_im]))
    have he : -I*(-I*(goodRadius n:ℂ))= -(goodRadius n:ℂ) := by rw [←mul_assoc];simp
    rw [he] at hw
    intro hp
    exact hp.2.elim (rectangle_lattice_factor_nonzero n) hw
  have hstrict (p : Parity) (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (s : ℂ)
      (hs : s∈PhysicalContourRadii.strictZeros p ell hell σ) :
      |(I*s).re|≠goodRadius n ∧ |(I*s).im|≠goodRadius n := by
    have hs0 := (ContinuedUP.strict_subset_closed σ hs.1).2
    have hneg : s.re<0 := by
      by_contra he
      exact (ContinuedUP.fullW_closed_nonzero p ell hell hσ (le_of_not_gt he) hs0 hs.1.le) hs.2
    let k := I*s
    have he : -I*k=s := by dsimp [k];rw [←mul_assoc];simp
    have hbank : 0<σ*k.re := by
      apply (physical_bank_dictionary σ k).mp
      rw [he]
      exact hs.1
    have hi : k.im<0 := by simpa [k,Complex.mul_im] using hneg
    constructor
    · intro hcoord
      have hw := hW n hn p σ k hσ hi.le hbank.le (Or.inl hcoord)
      rw [he] at hw
      exact hw hs.2
    · intro hcoord
      have hk : k.im= -goodRadius n := by
        change |k.im|=goodRadius n at hcoord
        rw [abs_of_neg hi] at hcoord
        linarith
      have hw := hW n hn p σ k hσ hi.le hbank.le (Or.inr hk)
      rw [he] at hw
      exact hw hs.2
  have hcutcoords (p : Parity) (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (v : ℝ)
      (hv : v∈possibleCutPoles p ell hell σ) :
      |(-I*(v:ℂ)).re|≠goodRadius n ∧ |(-I*(v:ℂ)).im|≠goodRadius n := by
    refine ⟨?_,?_⟩
    · simpa [Complex.mul_re] using hR.ne
    · intro he
      have hvR : v=goodRadius n := by simpa [Complex.mul_im,abs_neg,abs_of_pos hv.1] using he
      exact hcut p σ hσ (hvR ▸ hv)
  have hparity (p : Parity) (z : ℂ) (hz : z∈PhysicalContourRadii.parityPossible p ell hell) :
      |z.re|≠goodRadius n ∧ |z.im|≠goodRadius n := by
    rcases hz with (((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩)
    · exact hstrict p 1 (Or.inl rfl) s hs
    · exact hstrict p (-1) (Or.inr rfl) s hs
    · exact hcutcoords p 1 (Or.inl rfl) v hv
    · exact hcutcoords p (-1) (Or.inr rfl) v hv
  have hall (z : ℂ) (hz : z∈PhysicalContourRadii.allPossible ell hell) :
      |z.re|≠goodRadius n ∧ |z.im|≠goodRadius n := by
    rcases hz with rfl|hz
    · simpa using And.intro hR.ne hR.ne
    · rcases hz with hx|hz
      · exact hparity .axial z hx
      · exact hparity .polar z hz
  intro hbad
  rcases hbad with (((⟨z,hz,he⟩|⟨z,hz,he⟩)|⟨z,hz,he⟩)|⟨z,hz,he⟩)|he
  · exact (hall z hz).1 (by rw [he,abs_of_pos hR])
  · exact (hall z hz).2 (by rw [he,abs_of_pos hR])
  · exact (hall z hz).1 he
  · exact (hall z hz).2 he
  · exact hR.ne' (by simpa using he)

end RWZ.SpectralContourCompletion
