import RWZ.PhysicalIncidenceFrequency
import RWZ.ExteriorParityDomain
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace RWZ.PhysicalBankMeromorphic
open Set Filter Complex ExteriorJost
open scoped Topology

/-- A true physical RHP point in EACH strict bank, where the full IN/UP
Wronskian is nonzero by the actual energy theorem, not by a basis W. -/
theorem actual_nonzero_witness (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ s ∈ rayDampingDomain σ,ContinuedUP.fullW p ell hell σ s≠0 := by
  let a : ℂ := 1-speed σ
  have ha : a ∈ rayDampingDomain σ := by
    rcases hσ with rfl|rfl <;>
      norm_num [a,rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im]
  have har : a.re=1 := by simp [a,speed,Complex.mul_re]
  have ha0 : a≠0 := by intro he; simp [he] at har
  exact ⟨a,ha,ContinuedUP.fullW_closed_nonzero p ell hell hσ
    (by rw [har]; norm_num) ha0 ha.le⟩

/-- The actual full W cannot vanish identically in any interior
neighborhood. A desired nonzero-W assumption is not an input. -/
theorem actual_fullW_not_locally_zero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s0 : ℂ} (hs0 : s0 ∈ rayDampingDomain σ) :
    ¬ ∀ᶠ s in 𝓝 s0,ContinuedUP.fullW p ell hell σ s=0 := by
  intro hz
  obtain ⟨a,ha,hWa⟩ := actual_nonzero_witness p ell hell hσ
  have he := (PhysicalIncidence.fullW_strict_analytic p ell hell hσ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (exterior_parity_domain_preconnected σ) hs0 hz
  exact hWa (he ha)

theorem actual_fullW_isolated (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s0 : ℂ} (hs0 : s0 ∈ rayDampingDomain σ) :
    ∀ᶠ s in 𝓝[≠] s0,ContinuedUP.fullW p ell hell σ s≠0 :=
  ((PhysicalIncidence.fullW_strict_analytic p ell hell hσ s0 hs0).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (actual_fullW_not_locally_zero p ell hell hσ hs0)

/-- Every actual denominator has finite local vanishing order. No
simple-root or genuine-pole assertion is included. -/
theorem actual_fullW_local_factor (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s0 : ℂ} (hs0 : s0 ∈ rayDampingDomain σ) :
    ∃ (n : ℕ) (g : ℂ→ℂ),AnalyticAt ℂ g s0 ∧ g s0≠0 ∧
      ∀ᶠ s in 𝓝 s0,ContinuedUP.fullW p ell hell σ s=(s-s0)^n*g s := by
  simpa only [smul_eq_mul] using
    ((PhysicalIncidence.fullW_strict_analytic p ell hell hσ s0 hs0).exists_eventuallyEq_pow_smul_nonzero_iff).mpr
        (actual_fullW_not_locally_zero p ell hell hσ hs0)

end RWZ.PhysicalBankMeromorphic
