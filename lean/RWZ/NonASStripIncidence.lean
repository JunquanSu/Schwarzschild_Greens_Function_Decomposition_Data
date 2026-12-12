import RWZ.NonASStripIncidenceParity

namespace RWZ.NonASStripIncidence
open Complex Filter
open scoped Topology

/-- Actual filled source denominator, BOTH parities and banks, with the
non-AS condition explicit and with NO high-integer cutoff. -/
theorem actual_nonAS_filled_W_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) (hAS : N≠removableASIndex ell) :
    HorizonCutCancellation.clearedW p ell hell σ N (HorizonCutCancellation.latticePoint N)≠0 :=
  (HorizonCutCancellation.actual_nonAS_cleared_W_nonzero_iff p ell hell hσ N hN hAS).mpr
    (actual_reducedW_nonzero p ell hell hσ hN hAS)

/-- Actual analytic EXTENSION for every spatial pair. The correctly filled
quotient is analytic and equals the actual Green germ on a punctured
neighborhood. Its value is not confused with the raw assigned pole-center
value of the unfilled Green quotient. -/
theorem actual_nonAS_green_extension (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) (hAS : N≠removableASIndex ell) (X Y : ℝ) :
    AnalyticAt ℂ (fun s=>HorizonCutCancellation.clearedKernel p ell hell σ N s X Y)
      (HorizonCutCancellation.latticePoint N) ∧
    (fun s=>HorizonCutCancellation.clearedKernel p ell hell σ N s X Y)
      =ᶠ[𝓝[≠] (HorizonCutCancellation.latticePoint N)]
      (fun s=>FrequencyContourMeromorphic.germGreen p ell hell σ s X Y) :=
  HorizonCutCancellation.actual_nonAS_kernel_extension p ell hell hσ N hN hAS
    (actual_reducedW_nonzero p ell hell hσ hN hAS) X Y

/-- Actual family pole exclusion on the ENTIRE non-AS positive lattice.
No large-N asymptotic matching or missing small-N incidence input remains
in this theorem. -/
theorem actual_nonAS_not_cut_pole (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) (hAS : N≠removableASIndex ell) :
    ¬FrequencyContourMeromorphic.IsCutPole p ell hell σ ((N:ℝ)/2) := by
  intro hp
  exact actual_reducedW_nonzero p ell hell hσ hN hAS
    ((HorizonCutCancellation.actual_nonAS_cut_pole_iff p ell hell hσ N hN hAS).mp hp)

/-- Any actual Green-family pole on a positive integer horizon lattice
must be at the AS index. This does NOT assert absence of the AS pole. -/
theorem actual_lattice_pole_only_AS (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N)
    (hp : FrequencyContourMeromorphic.IsCutPole p ell hell σ ((N:ℝ)/2)) :
    N=removableASIndex ell := by
  by_contra hne
  exact actual_nonAS_not_cut_pole p ell hell hσ hN hne hp

/-- Whole positive-integer lattice consumer: retain AS explicitly; every
other point has a nonzero filled physical source denominator, no family
pole, and an actual analytic extension for ALL finite spatial pairs. -/
theorem actual_full_integer_lattice_classification (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N) :
    N=removableASIndex ell ∨
      (HorizonCutCancellation.clearedW p ell hell σ N (HorizonCutCancellation.latticePoint N)≠0 ∧
       ¬FrequencyContourMeromorphic.IsCutPole p ell hell σ ((N:ℝ)/2) ∧
       ∀X Y : ℝ,AnalyticAt ℂ (fun s=>HorizonCutCancellation.clearedKernel p ell hell σ N s X Y)
         (HorizonCutCancellation.latticePoint N) ∧
       (fun s=>HorizonCutCancellation.clearedKernel p ell hell σ N s X Y)
         =ᶠ[𝓝[≠] (HorizonCutCancellation.latticePoint N)]
         (fun s=>FrequencyContourMeromorphic.germGreen p ell hell σ s X Y)) := by
  by_cases hAS : N=removableASIndex ell
  · exact Or.inl hAS
  · exact Or.inr ⟨actual_nonAS_filled_W_nonzero p ell hell hσ hN hAS,
      actual_nonAS_not_cut_pole p ell hell hσ hN hAS,
      fun X Y=>actual_nonAS_green_extension p ell hell hσ hN hAS X Y⟩

end RWZ.NonASStripIncidence
