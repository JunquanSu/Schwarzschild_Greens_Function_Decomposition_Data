import RWZ.NonLatticeCutPoleChartsIdentification
import RWZ.NonLatticeCutPoleEnergyOrigin
import RWZ.NonLatticeCutPoleSource
import RWZ.NonLatticeCutPolePhase
import RWZ.NonASStripIncidence

namespace RWZ.NonLatticeCutPole.RealRate
open Set Filter Metric Complex ExteriorJost
open scoped Topology
noncomputable def nu (β : ℝ) : ℂ := (β:ℂ)/2
noncomputable def freq (β : ℝ) : ℂ := -nu β
noncomputable def coefficient (ell : ℕ) (hell : 2≤ell) (β : ℝ) (upper : Bool) : ℂ :=
  PhysicalIncidence.Aref .axial ell hell (NegativeRadialCharts.sign upper) (freq β)*
    Bank.bankFactor β (NegativeRadialCharts.sign upper)
theorem frequency_dictionary (β : ℝ) : freq β=frequency (β/2) := by
  simp [freq,nu,frequency,Complex.ofReal_div]
theorem bank_frequency_dictionary (β : ℝ) : Bank.frequency β=freq β := rfl
theorem freq_nonzero {β : ℝ} (hβ : 0<β) : freq β≠0 := Bank.frequency_nonzero hβ
theorem freq_nonresonant {β : ℝ} (hn : NonLattice (β/2)) : HorizonNonresonant (freq β) := by
  rw [frequency_dictionary]
  exact actual_horizon_nonresonant hn
theorem coefficient_nonzero (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    (hn : NonLattice (β/2)) (upper : Bool)
    (hW : ContinuedUP.fullW .axial ell hell (NegativeRadialCharts.sign upper) (freq β)=0) :
    coefficient ell hell β upper≠0 := by
  apply mul_ne_zero _ (Bank.bank_factor_nonzero β _)
  have hw : ContinuedUP.fullW .axial ell hell (NegativeRadialCharts.sign upper) (frequency (β/2))=0 := by
    simpa only [frequency_dictionary] using hW
  simpa only [frequency_dictionary] using actual_Aref_nonzero_of_W_zero .axial ell hell
    (show 0<β/2 by linarith) hn (NegativeRadialCharts.sign_cases upper) hw
end RWZ.NonLatticeCutPole.RealRate
