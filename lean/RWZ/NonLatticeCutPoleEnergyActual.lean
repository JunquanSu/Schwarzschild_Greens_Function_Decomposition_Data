import RWZ.NonLatticeCutPoleEnergyDecay

namespace RWZ.NonLatticeCutPole.Energy
open Set Filter Complex
open NegativeRadialEnergy
open scoped Topology

/-- The constructed actual negative-radial RW field cannot have both rows
vanishing at the origin. No source incidence or origin bound is assumed. -/
theorem actual_cannot_vanish_origin {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) :
    ¬(Tendsto (value L β) (𝓝[<] (0:ℝ)) (𝓝 0) ∧
      Tendsto (first L β) (𝓝[<] (0:ℝ)) (𝓝 0)) := by
  rintro ⟨hv,hf⟩
  have hb := actual_negative_infinity_rows hL hN
  have hz := negative_interval_zero (by positivity : 0<(β:ℝ)/2) hL
    (fun _ hr=>actual_value_hasDeriv hL hN hr) (fun _ hr=>actual_first_hasDeriv hL hN hr)
    hb.1 hb.2 hv hf
  obtain ⟨x,hx,hn⟩ := Left.actual_nonzero_left_tail hL hN 0
  apply hn
  simpa only [value,Complex.ofReal_neg] using hz (-x) (by linarith)

theorem actual_physical_cannot_vanish_origin (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hN : 0<β) :
    ¬(Tendsto (value (multipoleL ell) β) (𝓝[<] (0:ℝ)) (𝓝 0) ∧
      Tendsto (first (multipoleL ell) β) (𝓝[<] (0:ℝ)) (𝓝 0)) :=
  actual_cannot_vanish_origin (by linarith [multipole_L_bound ell hell]) hN

end RWZ.NonLatticeCutPole.Energy
