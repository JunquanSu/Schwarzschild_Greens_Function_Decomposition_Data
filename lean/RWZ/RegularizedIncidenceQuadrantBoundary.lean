import RWZ.RegularizedIncidenceQuadrantLocal

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric Complex ExteriorJost PhysicalIncidenceProjector
open scoped Topology

noncomputable def originRadius (p : Parity) (ell : ℕ) : ℝ := max 1 (threshold p ell 1)

def closedExterior (p : Parity) (ell : ℕ) : Set ℂ :=
  {k | 0 ≤ k.re ∧ k.im ≤ 0 ∧ originRadius p ell ≤ ‖k‖}

theorem valueS_continuous_exterior_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.im ≤ 0) (hre : s.re ≤ 0) (hn : originRadius p ell ≤ ‖s‖) :
    ContinuousWithinAt (valueS p ell hell) {t : ℂ | t.im ≤ 0} s := by
  by_cases hi : s.im < 0
  · exact (valueS_analytic p ell hell hi).continuousAt.continuousWithinAt
  · have hz : s.im=0 := by linarith
    have hsreal : s=(s.re:ℂ) := by apply Complex.ext <;> simp [hz]
    have hnorm : ‖s‖= -s.re := by
      rw [hsreal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hre]
      simp only [Complex.ofReal_re]
    exact valueS_continuous_closed_at p ell hell hs
      ((le_max_right _ _).trans (by simpa only [←hnorm] using hn))

/-- Continuous extension on BOTH axes of the actual fourth quadrant,
including every sufficiently high horizon lattice point. -/
theorem value_continuous_closed_exterior (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ContinuousOn (value p ell hell) (closedExterior p ell) := by
  intro k hk
  have him : (-I*k).im ≤ 0 := by simpa [Complex.mul_im] using neg_nonpos.mpr hk.1
  have hre : (-I*k).re ≤ 0 := by simpa [Complex.mul_re] using hk.2.1
  have hn : originRadius p ell ≤ ‖-I*k‖ := by
    simpa only [norm_mul,norm_neg,norm_I,one_mul] using hk.2.2
  have hc := valueS_continuous_exterior_at p ell hell him hre hn
  exact hc.comp ((continuous_const.mul continuous_id).continuousAt.continuousWithinAt)
    (by intro z hz; simpa [Complex.mul_im] using neg_nonpos.mpr hz.1)

/-- Exact NIA chart for Locke's independent N1 estimate. This is the
regularized analytic value even when R=N/2; no raw pole assignment. -/
theorem value_NIA_eq_hatA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {R : ℝ} (hR : threshold p ell 1 ≤ R) :
    value p ell hell (-I*(R:ℂ))=hatA p ell hell 1 R 1 (-(R:ℂ)) := by
  unfold value
  have he : -I*(-I*(R:ℂ))= -(R:ℂ) := by ring_nf; simp only [I_sq]; ring
  rw [he]
  exact valueS_eq_hatA p ell hell (by norm_num : (0:ℝ)<1) hR
    (mem_ball_self (by norm_num : (0:ℝ)<1)) (by simp)

theorem value_NIA_eq_bankHatA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {R : ℝ} (hR : threshold p ell 1 ≤ R) :
    value p ell hell (-I*(R:ℂ))=bankHatA p ell hell 1 R 1 (-(R:ℂ)) := by
  simpa [bankHatA,bankScale] using value_NIA_eq_hatA p ell hell hR

end RWZ.RegularizedIncidenceQuadrant
