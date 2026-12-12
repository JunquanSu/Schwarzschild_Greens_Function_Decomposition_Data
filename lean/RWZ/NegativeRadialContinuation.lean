import RWZ.NegativeRadialContinuationUnits

namespace RWZ.NegativeRadialContinuation
open Complex Filter
open scoped Topology

theorem actual_left_jost_state {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    AnalyticOnNhd ℂ (value L N) domain ∧ AnalyticOnNhd ℂ (first L N) domain ∧
    ∀r∈domain,HasDerivAt (value L N) ((r/(r-1))*first L N r) r ∧
      HasDerivAt (first L N) ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N r) r :=
  ⟨value_analytic L N,first_analytic L N,fun _ hr=>⟨value_hasDeriv hL hN hr,first_hasDeriv hL hN hr⟩⟩

theorem physical_multipole_left_jost (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) :
    AnalyticOnNhd ℂ (value (multipoleL ell) N) domain ∧
    AnalyticOnNhd ℂ (first (multipoleL ell) N) domain ∧
    ∀r∈domain,HasDerivAt (value (multipoleL ell) N) ((r/(r-1))*first (multipoleL ell) N r) r ∧
      HasDerivAt (first (multipoleL ell) N)
        ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential (multipoleL ell) r)*value (multipoleL ell) N r) r :=
  actual_left_jost_state (by linarith [multipole_L_bound ell hell]) hN

end RWZ.NegativeRadialContinuation
