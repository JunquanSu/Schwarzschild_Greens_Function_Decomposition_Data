import RWZ.RegularizedIncidenceParityBoundary

namespace RWZ.RegularizedIncidenceParity
open Set Filter Metric Complex Real
open scoped Topology

/-- The SAME actual model error on the closed exterior quarter, for
either physical parity. No independent Z matching is assumed or rebuilt. -/
theorem error_eq_RW (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) {k : ℂ}
    (hre : 0 ≤ k.re) (him : k.im ≤ 0) (hn : radius ell ≤ ‖k‖) :
    RegularizedIncidenceQuadrant.error p ell hell k=
      RegularizedIncidenceQuadrant.error .axial ell hell k := by
  cases p with
  | axial => rfl
  | polar => exact actual_error_closed_parity ell hell hre him hn

/-- One actual cutoff and ONE set of constants works for BOTH parities.
All quantitative estimates are transported from frozen RW, while both
annular regularities are the genuine backend's own closed-bank facts. -/
theorem actual_both_backend (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M CR CN : ℝ, 1 ≤ R0 ∧ radius ell ≤ R0 ∧
      0 < M ∧ 0 < CR ∧ 0 < CN ∧ ∀ p : Parity,
      RegularizedIncidenceQuadrant.originRadius p ell ≤ R0 ∧
      (∀ k : ℂ, 0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ →
        ‖RegularizedIncidenceQuadrant.error p ell hell k‖ ≤ M) ∧
      (∀ r R : ℝ, R0 ≤ r → DiffContOnCl ℂ (RegularizedIncidenceQuadrant.error p ell hell)
        (fourthQuadrantAnnulus r R)) ∧
      (∀ R : ℝ, R0 ≤ R →
        ‖RegularizedIncidenceQuadrant.error p ell hell (R:ℂ)‖ ≤ CR/R ∧
        ‖RegularizedIncidenceQuadrant.error p ell hell (-I*(R:ℂ))‖ ≤ CN/sqrt R) := by
  obtain ⟨RG,M,CR,CN,hRG,hORG,hM,hCR,hCN,hb,hann,haxes⟩ :=
    RegularizedIncidenceQuadrant.actual_RW_backend ell hell
  let R0 := max RG (radius ell)
  have hG : RG ≤ R0 := le_max_left _ _
  have hP : radius ell ≤ R0 := le_max_right _ _
  have hR1 : 1 ≤ R0 := hRG.trans hG
  refine ⟨R0,M,CR,CN,hR1,hP,hM,hCR,hCN,?_⟩
  intro p
  have hOrigin : RegularizedIncidenceQuadrant.originRadius p ell ≤ R0 := by
    cases p with
    | axial => exact (radius_origins ell).1.le.trans hP
    | polar => exact (radius_origins ell).2.le.trans hP
  refine ⟨hOrigin,?_,?_,?_⟩
  · intro k hre him hn
    rw [error_eq_RW p ell hell hre him (hP.trans hn)]
    exact hb k hre him (hG.trans hn)
  · intro r R hr
    exact RegularizedIncidenceQuadrant.error_diffContOnCl p ell hell (hOrigin.trans hr)
  · intro R hR
    have hp : 0 < R := lt_of_lt_of_le (by linarith : 0 < R0) hR
    have hnR : radius ell ≤ ‖(R:ℂ)‖ := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using hP.trans hR
    have hnN : radius ell ≤ ‖-I*(R:ℂ)‖ := by
      simpa only [norm_mul,norm_neg,norm_I,one_mul] using hnR
    rw [error_eq_RW p ell hell (by simpa using hp.le) (by simp) hnR,
      error_eq_RW p ell hell (by simp [Complex.mul_re])
        (by simpa [Complex.mul_im] using neg_nonpos.mpr hp.le) hnN]
    exact haxes R (hG.trans hR)

/-- Same interface as frozen actual_RW_backend, now unconditional for
ANY physical parity. The enlarged radius clears both origin disks and
both algebraically special Darboux denominators automatically. -/
theorem actual_backend (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M CR CN : ℝ, 1 ≤ R0 ∧ RegularizedIncidenceQuadrant.originRadius p ell ≤ R0 ∧
      0 < M ∧ 0 < CR ∧ 0 < CN ∧
      (∀ k : ℂ, 0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ →
        ‖RegularizedIncidenceQuadrant.error p ell hell k‖ ≤ M) ∧
      (∀ r R : ℝ, R0 ≤ r → DiffContOnCl ℂ (RegularizedIncidenceQuadrant.error p ell hell)
        (fourthQuadrantAnnulus r R)) ∧
      (∀ R : ℝ, R0 ≤ R →
        ‖RegularizedIncidenceQuadrant.error p ell hell (R:ℂ)‖ ≤ CR/R ∧
        ‖RegularizedIncidenceQuadrant.error p ell hell (-I*(R:ℂ))‖ ≤ CN/sqrt R) := by
  obtain ⟨R0,M,CR,CN,hR0,_,hM,hCR,hCN,hb⟩ := actual_both_backend ell hell
  obtain ⟨hO,hbound,hann,haxes⟩ := hb p
  exact ⟨R0,M,CR,CN,hR0,hO,hM,hCR,hCN,hbound,hann,haxes⟩

theorem actual_Z_backend (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M CR CN : ℝ, 1 ≤ R0 ∧ RegularizedIncidenceQuadrant.originRadius .polar ell ≤ R0 ∧
      0 < M ∧ 0 < CR ∧ 0 < CN ∧
      (∀ k : ℂ, 0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ →
        ‖RegularizedIncidenceQuadrant.error .polar ell hell k‖ ≤ M) ∧
      (∀ r R : ℝ, R0 ≤ r → DiffContOnCl ℂ (RegularizedIncidenceQuadrant.error .polar ell hell)
        (fourthQuadrantAnnulus r R)) ∧
      (∀ R : ℝ, R0 ≤ R →
        ‖RegularizedIncidenceQuadrant.error .polar ell hell (R:ℂ)‖ ≤ CR/R ∧
        ‖RegularizedIncidenceQuadrant.error .polar ell hell (-I*(R:ℂ))‖ ≤ CN/sqrt R) :=
  actual_backend .polar ell hell

/-- Uniform bounded actual F itself, with shared constants for RW/Z. -/
theorem actual_both_value_bound (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 M : ℝ, 1 ≤ R0 ∧ radius ell ≤ R0 ∧ 0 < M ∧ ∀ p : Parity, ∀ k : ℂ,
      0 ≤ k.re → k.im ≤ 0 → R0 ≤ ‖k‖ → ‖RegularizedIncidenceQuadrant.value p ell hell k‖ ≤ M := by
  obtain ⟨R0,M,CR,CN,hR0,hP,hM,hCR,hCN,hb⟩ := actual_both_backend ell hell
  refine ⟨R0,M+4,hR0,hP,by positivity,?_⟩
  intro p k hre him hn
  have he := (hb p).2.1 k hre him hn
  calc
    _ = ‖RegularizedIncidenceQuadrant.error p ell hell k+incidenceModel k‖ := by
      unfold RegularizedIncidenceQuadrant.error
      rw [sub_add_cancel]
    _ ≤ ‖RegularizedIncidenceQuadrant.error p ell hell k‖+‖incidenceModel k‖ := norm_add_le _ _
    _ ≤ M+4 := add_le_add he (RegularizedIncidenceQuadrant.model_closed_quadrant_bound hre)

end RWZ.RegularizedIncidenceParity
