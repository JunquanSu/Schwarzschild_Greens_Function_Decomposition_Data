import RWZ.NegativeRadialEnergyZero
import RWZ.NegativeRadialEnergyState
import RWZ.NegativeRadialEnergyDecay

namespace RWZ.NegativeRadialEnergy
open Set Filter Complex
open scoped Topology

/-- The constructed actual negative-radial RW field cannot have both rows
vanishing at the origin. No source incidence or origin bound is assumed. -/
theorem actual_cannot_vanish_origin {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    ¬(Tendsto (value L N) (𝓝[<] (0:ℝ)) (𝓝 0) ∧
      Tendsto (first L N) (𝓝[<] (0:ℝ)) (𝓝 0)) := by
  rintro ⟨hv,hf⟩
  have hb := actual_negative_infinity_rows hL hN
  have hz := negative_interval_zero (by positivity : 0<(N:ℝ)/2) hL
    (fun _ hr=>actual_value_hasDeriv hL hN hr) (fun _ hr=>actual_first_hasDeriv hL hN hr)
    hb.1 hb.2 hv hf
  obtain ⟨x,hx,hn⟩ := NegativeRadialContinuation.actual_nonzero_left_tail hL hN 0
  apply hn
  simpa only [value,Complex.ofReal_neg] using hz (-x) (by linarith)

theorem actual_physical_cannot_vanish_origin (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) :
    ¬(Tendsto (value (multipoleL ell) N) (𝓝[<] (0:ℝ)) (𝓝 0) ∧
      Tendsto (first (multipoleL ell) N) (𝓝[<] (0:ℝ)) (𝓝 0)) :=
  actual_cannot_vanish_origin (by linarith [multipole_L_bound ell hell]) hN

end RWZ.NegativeRadialEnergy
