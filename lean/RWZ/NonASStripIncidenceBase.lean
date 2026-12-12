import RWZ.HorizonCutCancellation
import RWZ.HorizonExteriorBridge
import RWZ.NegativeRadialCharts
import RWZ.NIADensityBanks

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex ExteriorJost
open scoped Topology

noncomputable def nu (N : ℕ) : ℂ := (N:ℂ)/2
noncomputable def coefficient (ell : ℕ) (hell : 2≤ell) (N : ℕ) (upper : Bool) : ℂ :=
  PhysicalIncidence.Ainc .axial ell hell (-NegativeRadialCharts.sign upper) (nu N)*
    NegativeRadialBank.bankFactor N (NegativeRadialCharts.sign upper)

theorem nu_nonzero {N : ℕ} (hN : 0<N) : nu N≠0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (by norm_num)

theorem nu_re_positive {N : ℕ} (hN : 0<N) : 0<(nu N).re := by
  have hn : 0<(N:ℝ)/2 := by positivity
  simpa [nu,Complex.div_re] using hn

/-- Exact source-component dictionary. Delta is the existing actual
companion/UP W, not the full source W at the opposite frequency. -/
theorem actual_reflection_reducedW (ell : ℕ) (hell : 2≤ell) (N : ℕ) (σ : ℝ) :
    PhysicalIncidence.Aref .axial ell hell (-σ) (nu N)=
      -HorizonCutCancellation.reducedW .axial ell hell σ N/(-2*nu N) := by
  unfold PhysicalIncidence.Aref HorizonCutCancellation.reducedW HorizonCutCancellation.latticePoint nu
  simp only [neg_neg,neg_div]
  unfold RWZ.wronskian
  ring

theorem actual_reflection_zero_of_Delta_zero (ell : ℕ) (hell : 2≤ell) (N : ℕ) (σ : ℝ)
    (hD : HorizonCutCancellation.reducedW .axial ell hell σ N=0) :
    PhysicalIncidence.Aref .axial ell hell (-σ) (nu N)=0 := by
  rw [actual_reflection_reducedW,hD,neg_zero,zero_div]

/-- This nonzero coefficient is the already proved POSITIVE-frequency
physical incidence, distinct from the remaining negative-frequency Delta. -/
theorem actual_coefficient_nonzero (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) (upper : Bool) :
    coefficient ell hell N upper≠0 := by
  have hs := RightJost.opposite_direction (NegativeRadialCharts.sign_cases upper)
  have hd : 0≤(damping (nu N) (-NegativeRadialCharts.sign upper)).re := by
    simp [nu,damping,speed,Complex.mul_re,Complex.div_re]
  exact mul_ne_zero (PhysicalIncidence.Ainc_closed_nonzero .axial ell hell hs
    (nu_re_positive hN).le (nu_nonzero hN) hd)
      (NegativeRadialBank.bank_factor_nonzero N (NegativeRadialCharts.sign upper))

end RWZ.NonASStripIncidence
