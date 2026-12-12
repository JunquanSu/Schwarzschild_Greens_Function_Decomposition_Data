import RWZ.QNMExhaustionIndex
import RWZ.RegularizedIncidenceParity

namespace RWZ.QNMExhaustion
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros ExteriorJost
open scoped Topology ComplexConjugate

theorem ordinary_incidence_parity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hd : s∈rayDampingDomain σ) :
    PhysicalIncidence.Ainc p ell hell σ s=PhysicalIncidence.Ainc .axial ell hell σ s := by
  cases p with
  | axial=>rfl
  | polar=>exact RegularizedIncidenceParity.actual_Ainc_strict_parity ell hell hσ hd

/-- Actual ordinary normalized source-W zeros on BOTH strict lower banks,
for BOTH potentials. Imaginary-cut values and finite low roots are not
enumerated by this theorem. -/
theorem actual_RWZ_high_zero_exhaustion (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, ∃ N0 : ℕ, 1≤R0 ∧ ∀ (σ : ℝ) (s : ℂ),
      (σ=1 ∨ σ= -1) → s.re≤0 → s∈rayDampingDomain σ → R0≤‖s‖ →
      (ContinuedUP.fullW p ell hell σ s=0 ↔ ∃ n : ℕ, N0≤n ∧
        ((σ=1 ∧ s=sPole ell hell n) ∨ (σ= -1 ∧ s=conj (sPole ell hell n)))) := by
  obtain ⟨R0,N0,hR,hb⟩ := actual_RW_high_zero_exhaustion ell hell
  refine ⟨R0,N0,hR,?_⟩
  intro σ s hσ hre hd hn
  have hs0 : s≠0 := ((ContinuedUP.strict_subset_closed σ) hd).2
  rw [←PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ hs0,
    ordinary_incidence_parity p ell hell hσ hd]
  rcases hσ with rfl|rfl
  · have him : s.im<0 := by
      change 0<(damping s 1).re at hd
      rw [RegularizedIncidenceQuadrant.damping_plus] at hd
      linarith
    simpa [show (1:ℝ)≠ -1 by norm_num] using hb s hre him hn
  · have him : 0<s.im := by
      change 0<(damping s (-1)).re at hd
      simpa [damping,speed,Complex.mul_re] using hd
    have htIm : (conj s).im<0 := by simp;linarith
    have ht0 : conj s≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hs0
    have htD : 0≤(damping (conj s) 1).re := by
      rw [RegularizedIncidenceQuadrant.damping_plus]
      exact neg_nonneg.mpr htIm.le
    have hc := PhysicalIncidenceN1.incidence_conjugate .axial ell hell ht0 htD
    simp at hc
    rw [hc]
    have he := hb (conj s) (by simpa using hre) htIm (by simpa using hn)
    constructor
    · intro hz
      have hz' : PhysicalIncidence.Ainc .axial ell hell 1 (conj s)=0 := by
        apply (map_eq_zero (starRingEnd ℂ)).mp
        exact hz
      obtain ⟨n,hi,hroot⟩ := he.mp hz'
      refine ⟨n,hi,Or.inr ⟨rfl,?_⟩⟩
      simpa using congrArg conj hroot
    · rintro ⟨n,hi,hroot⟩
      rcases hroot with hbad|hroot
      · norm_num at hbad
      · have heq : conj s=sPole ell hell n := by simpa using congrArg conj hroot.2
        have hz := he.mpr ⟨n,hi,heq⟩
        simp only [hz,map_zero]

end RWZ.QNMExhaustion
