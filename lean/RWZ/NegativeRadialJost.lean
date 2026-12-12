import RWZ.NegativeRadialJostBounds

/-! Actual RW negative-radial recessive family on the far left halfplane.
This packet does not identify it with either physical frequency bank. -/
namespace RWZ.NegativeRadialJost
open Complex Filter
open scoped Topology

theorem actual_far_jost_state {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    AnalyticOnNhd ℂ (value L N) (domain (cutoff L N)) ∧
    AnalyticOnNhd ℂ (first L N) (domain (cutoff L N)) ∧
    ∀r∈domain (cutoff L N),
      HasDerivAt (value L N) ((r/(r-1))*first L N r) r ∧
      HasDerivAt (first L N) ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N r) r :=
  ⟨value_analytic hL hN,first_analytic hL hN,fun _ hr=>
    ⟨value_hasDeriv hL hN hr,first_hasDeriv hL hN hr⟩⟩

theorem physical_multipole_far_jost (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) :
    AnalyticOnNhd ℂ (value (multipoleL ell) N) (domain (cutoff (multipoleL ell) N)) ∧
    AnalyticOnNhd ℂ (first (multipoleL ell) N) (domain (cutoff (multipoleL ell) N)) ∧
    ∀r∈domain (cutoff (multipoleL ell) N),
      HasDerivAt (value (multipoleL ell) N) ((r/(r-1))*first (multipoleL ell) N r) r ∧
      HasDerivAt (first (multipoleL ell) N)
        ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential (multipoleL ell) r)*value (multipoleL ell) N r) r :=
  actual_far_jost_state (by linarith [multipole_L_bound ell hell]) hN

end RWZ.NegativeRadialJost
