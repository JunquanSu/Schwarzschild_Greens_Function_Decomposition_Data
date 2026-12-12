import RWZ.GeneralASWalkEvaluationFullKernel
import RWZ.SpecialFrequencyStrengthContour
import RWZ.ExteriorParityStrength

namespace RWZ
open Set Filter Metric
open scoped Topology

noncomputable abbrev gascGamma (ell : ℕ) : ℝ := darbouxGamma (multipoleL ell)

theorem gasc_gamma_positive (ell : ℕ) (hell : 2≤ell) : 0<gascGamma ell :=
  special_gamma_positive (multipole_L_bound ell hell)

theorem gasc_gamma_ge_four (ell : ℕ) (hell : 2≤ell) : 4≤gascGamma ell := by
  have hL := multipole_L_bound ell hell
  dsimp [gascGamma,darbouxGamma]
  nlinarith

theorem gasc_frequency (ell : ℕ) : (removableASIndex ell:ℂ)=2*(gascGamma ell:ℂ) := by
  exact_mod_cast removable_as_index_frequency ell

theorem gasc_frequency_center (ell:ℕ) : (removableASIndex ell:ℂ)= -2*waeAS ell := by
  rw [gasc_frequency,waeAS]
  dsimp [gascGamma]
  ring

end RWZ
