import RWZ.LowFrequencyAmplitudeBankReference

namespace RWZ
open Filter
open scoped Topology

/-- All small-frequency angles. Physical bank signs/damping are part of P,
not an unproved matching or regularity assertion. -/
abbrev LowFrequencyAmplitudeBankEventually (P : ℂ → Prop) : Prop :=
  ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ s : ℂ, ‖s‖=ν → P s

theorem low_frequency_amplitude_bank_window_and {P Q : ℂ → Prop}
    (hp : LowFrequencyAmplitudeBankEventually P) (hq : LowFrequencyAmplitudeBankEventually Q) :
    LowFrequencyAmplitudeBankEventually (fun s => P s ∧ Q s) := by
  filter_upwards [hp,hq] with ν h1 h2 s hs
  exact ⟨h1 s hs,h2 s hs⟩

end RWZ
