import RWZ.SpectralContourCompletionQNMGeometry
import RWZ.QNMExhaustionBanks

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

theorem strict_fullW_parity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hd : s∈rayDampingDomain σ) :
    ContinuedUP.fullW p ell hell σ s=ContinuedUP.fullW .axial ell hell σ s := by
  have hs : s≠0 := ((ContinuedUP.strict_subset_closed σ) hd).2
  rw [PhysicalIncidence.fullW_eq_incidence p ell hell σ hs,
    PhysicalIncidence.fullW_eq_incidence .axial ell hell σ hs,
    QNMExhaustion.ordinary_incidence_parity p ell hell hσ hd]

theorem all_possible_strict_source (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hs : 0<σ*k.re)
    (hk : AllPossible ell hell k) :
    k.im≤0 ∧ ContinuedUP.fullW .axial ell hell σ (-I*k)=0 := by
  have hz : k≠0 := by intro h;subst k;simp at hs
  have hr : k.re≠0 := by intro h;rw [h,mul_zero] at hs;linarith
  have hget (p : Parity) {τ : ℝ} (hτ : τ=1 ∨ τ= -1)
      (hb : 0≤τ*k.re) (hp : PossiblePoint p ell hell τ k) :
      k.im≤0 ∧ ContinuedUP.fullW .axial ell hell σ (-I*k)=0 := by
    have hsame : τ=σ := by
      rcases hσ with rfl|rfl <;> rcases hτ with rfl|rfl
      · rfl
      · norm_num at hb hs
        linarith
      · norm_num at hb hs
        linarith
      · rfl
    subst τ
    rcases hp with he|⟨hi,he⟩
    · exact (hz he).elim
    · rcases he with hw|hcut
      · refine ⟨hi,?_⟩
        rw [←strict_fullW_parity p ell hell hσ ((physical_bank_dictionary σ k).mpr hs)]
        exact hw.2
      · exact (hr hcut.1).elim
  rcases hk with h1|h2|h3|h4
  · exact hget .axial (Or.inl rfl) h1.1 h1.2
  · exact hget .axial (Or.inr rfl) h2.1 h2.2
  · exact hget .polar (Or.inl rfl) h3.1 h3.2
  · exact hget .polar (Or.inr rfl) h4.1 h4.2

/-- Every sufficiently large conservative STRICT-bank possible center is
an actual selected root on its correct bank. Axis lattice/AS centers are
outside this statement and remain in their separately evaluated sum. -/
theorem actual_high_strict_possible_exhaustion (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ, ∃ N : ℕ,1≤A ∧ ∀ (σ : ℝ) (k : ℂ),
      (σ=1 ∨ σ= -1) → 0<σ*k.re → A≤‖k‖ → AllPossible ell hell k →
      ∃ n : ℕ,N≤n ∧
        ((σ=1 ∧ k=kPole ell hell n) ∨ (σ= -1 ∧ k=I*conj (sPole ell hell n))) := by
  obtain ⟨A,N,hA,hzeros⟩ := QNMExhaustion.actual_RWZ_high_zero_exhaustion .axial ell hell
  refine ⟨A,N,hA,?_⟩
  intro σ k hσ hs hn hk
  have hz := all_possible_strict_source ell hell hσ hs hk
  have hd := (physical_bank_dictionary σ k).mpr hs
  have hh := (hzeros σ (-I*k) hσ (by simpa using hz.1) hd
    (by simpa only [norm_mul,norm_neg,norm_I,one_mul] using hn)).mp hz.2
  obtain ⟨n,hi,he⟩ := hh
  refine ⟨n,hi,?_⟩
  rcases he with he|he
  · exact Or.inl ⟨he.1,by
      have h := congrArg (fun s : ℂ => I*s) he.2
      simpa only [kPole,←mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul] using h⟩
  · exact Or.inr ⟨he.1,by
      have h := congrArg (fun s : ℂ => I*s) he.2
      simpa only [←mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul] using h⟩

end RWZ.SpectralContourCompletion
