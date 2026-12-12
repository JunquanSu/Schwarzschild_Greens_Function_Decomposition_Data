import RWZ.FrequencyContourMeromorphic

namespace RWZ.FrequencyContourMeromorphic
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- A genuine open complex neighborhood of each finite cut center is
meromorphic, and its puncture is analytic. This is stronger than a mere
limit along the real axis or one fixed approach sequence. -/
theorem actual_local_meromorphic_neighborhood (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) (X Y : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      MeromorphicOn (fun s => germGreen p ell hell σ s X Y) (ball (-(ν:ℂ)) r) ∧
      ∀ s ∈ ball (-(ν:ℂ)) r, s ≠ -(ν:ℂ) →
        AnalyticAt ℂ (fun t => germGreen p ell hell σ t X Y) s := by
  have hm := actual_green_germ_meromorphic p ell hell hσ hν X Y
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp hm.eventually_analyticAt
  refine ⟨r,hr,?_,fun s hs hn => hb ⟨hs,hn⟩⟩
  intro s hs
  by_cases he : s = -(ν:ℂ)
  · subst s; exact hm
  · exact (hb ⟨hs,he⟩).meromorphicAt

/-- A genuine negative Laurent order for at least one source/observer.
Proof witnesses are meromorphy proofs, not desired physical premises. -/
def IsCutPole (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ ν : ℝ) : Prop :=
  ∃ X Y : ℝ, ∃ h : MeromorphicAt (fun s => germGreen p ell hell σ s X Y) (-(ν:ℂ)),
    h.order < 0

theorem actual_pole_retained (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν)
    (hp : IsCutPole p ell hell σ ν) : ν ∈ possibleCutPoles p ell hell σ := by
  by_contra hnot
  obtain ⟨X,Y,hm,hord⟩ := hp
  have ha := actual_green_analytic_off_exclusions p ell hell hσ hν hnot X Y
  have hnon : 0 ≤ hm.order := ha.meromorphicAt_order_nonneg
  exact (not_lt_of_ge hnon) hord

/-- Thus GENUINE actual finite-bank poles, not only the conservative
exclusions, form a locally finite set on the positive-frequency cut. -/
theorem actual_poles_locally_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball ν r,
      0 < t → IsCutPole p ell hell σ t → t=ν := by
  obtain ⟨r,hr,hb⟩ := actual_possible_poles_isolated p ell hell hσ hν
  exact ⟨r,hr,fun t ht hp hpol => hb t ht (actual_pole_retained p ell hell hσ hp hpol)⟩

theorem actual_compact_poles_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {K : Set ℝ} (hK : IsCompact K) (hKν : K ⊆ Ioi 0) :
    {ν ∈ K | IsCutPole p ell hell σ ν}.Finite :=
  (actual_compact_possible_poles_finite p ell hell hσ hK hKν).subset
    (fun _ h => ⟨h.1,actual_pole_retained p ell hell hσ (hKν h.1) h.2⟩)

end RWZ.FrequencyContourMeromorphic
