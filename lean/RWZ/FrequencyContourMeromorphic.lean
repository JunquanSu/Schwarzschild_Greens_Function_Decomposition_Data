import RWZ.FrequencyContourMeromorphicCompact

namespace RWZ.FrequencyContourMeromorphic
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- Finite negative integer/half-integer horizon frequencies are retained
without assuming either their obstruction or their regularized W nonzero. -/
theorem actual_lattice_retained (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    (N:ℝ)/2 ∈ possibleCutPoles p ell hell σ := by
  refine ⟨by positivity,Or.inl ?_⟩
  unfold latticeFactor
  rw [show (2*Real.pi:ℂ)*(-(((N:ℝ)/2:ℝ):ℂ)) = -((N:ℂ)*Real.pi) by push_cast; ring,
    Complex.sin_neg,Complex.sin_nat_mul_pi,neg_zero]

/-- In particular the genuine polar AS pole is retained; the same
conservative set may retain removable RW points. No AS division is used. -/
theorem actual_AS_retained (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) :
    darbouxGamma (multipoleL ell) ∈ possibleCutPoles p ell hell σ := by
  have h := actual_lattice_retained p ell hell σ (removable_as_index_positive ell hell)
  rw [removable_as_index_frequency] at h
  simpa using h

/-- Actual local W has a finite Laurent order and a nonzero analytic unit.
This does not say that the order is zero, or that every zero is simple. -/
theorem actual_denominator_Laurent (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ∃ (n : ℤ) (a : ℂ → ℂ), AnalyticAt ℂ a (-(ν:ℂ)) ∧ a (-(ν:ℂ)) ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] (-(ν:ℂ)), germW p ell hell σ s = (s+(ν:ℂ))^n * a s := by
  have hm := actual_germW_meromorphic p ell hell hσ hν
  have hfin : hm.order ≠ ⊤ := fun h => actual_germW_not_locally_zero p ell hell hσ hν
    (hm.order_eq_top_iff.mp h)
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  obtain ⟨a,ha,han,he⟩ := hm.order_eq_int_iff.mp hn.symm
  exact ⟨n,a,ha,han,by simpa only [sub_neg_eq_add,smul_eq_mul] using he⟩

/-- The finite-annulus CUT framework, for BOTH actual banks/parities and
all source/observer positions. F is finite and contains every possible
boundary singularity; unknown finite low-N poles are NOT discarded.
The final conjunct supplies actual ordinary overlap and nonzero source W.
This is not a Cauchy contour-integral or zero-origin/Jordan theorem. -/
theorem actual_finite_cut_framework (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ε R : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ,
      (∀ ν ∈ Icc ε R, ν ∈ F ↔ ν ∈ possibleCutPoles p ell hell σ) ∧
      (∀ ν ∈ Icc ε R,
        (∀ X Y : ℝ, MeromorphicAt (fun s => germGreen p ell hell σ s X Y) (-(ν:ℂ))) ∧
        (ν ∉ F → ∀ X Y : ℝ, AnalyticAt ℂ (fun s => germGreen p ell hell σ s X Y) (-(ν:ℂ))) ∧
        (∀ᶠ s in 𝓝[rayDampingDomain σ] (-(ν:ℂ)),
          ContinuedUP.fullW p ell hell σ s ≠ 0 ∧
          ∀ X Y : ℝ, germGreen p ell hell σ s X Y = ContinuedUP.green p ell hell σ s X Y)) := by
  classical
  have hf := actual_annulus_possible_poles_finite p ell hell hσ (R:=R) hε
  refine ⟨hf.toFinset,?_,?_⟩
  · intro ν hν
    simp only [Finite.mem_toFinset,mem_inter_iff,hν,true_and]
  · intro ν hν
    have hp : 0 < ν := lt_of_lt_of_le hε hν.1
    refine ⟨fun X Y => actual_green_germ_meromorphic p ell hell hσ hp X Y,?_,?_⟩
    · intro hnot X Y
      apply actual_green_analytic_off_exclusions p ell hell hσ hp _ X Y
      intro he
      exact hnot (hf.mem_toFinset.mpr ⟨hν,he⟩)
    · exact (actual_bank_neighborhood p ell hell hσ hp).mono (fun _ h => ⟨h.1,h.2.1⟩)

end RWZ.FrequencyContourMeromorphic
