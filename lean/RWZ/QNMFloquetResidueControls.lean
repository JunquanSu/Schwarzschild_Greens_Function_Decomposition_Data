import RWZ.QNMFloquetResidueAlgebra

namespace RWZ.QNMFloquetResidue
open Complex Set Filter
open scoped Topology

/-- A planted, nonphysical period with distinct eigenvalues. It tests the
logical converse; it is not used as an RW/Z scattering oracle. -/
noncomputable def plantedPeriod : RadialState →L[ℂ] RadialState :=
  ((2:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((1/2:ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem planted_period_apply (v : RadialState) :
    plantedPeriod v=(2*v.1,v.2/2) := by
  simp [plantedPeriod,smul_eq_mul]
  ring

/-- A zero of kappa ALONE does not identify an ingoing-horizon QNM.
The other horizon eigenstate also yields a zero, even with a nonzero gap. -/
theorem kappa_zero_is_not_incidence_zero :
    horizonStateDet ((1,0):RadialState) (0,-2)= -2 ∧
    kappa plantedPeriod (0,-2)=0 ∧
    (-horizonStateDet ((1,0):RadialState) (0,-2)/2:ℂ)=1 ∧
    (2-(1/2):ℂ)≠0 := by
  norm_num [kappa,planted_period_apply,horizonStateDet]

theorem planted_source_factor :
    ((1/(3:ℂ))/(-2*(-1)*5))= -(2-(1/2:ℂ))/(2*(-1)*((2-(1/2:ℂ))*3*5)) :=
  source_residue_scalar (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wrong_source_residue_sign : (1/(3:ℂ))/(-2*(-1)*5)≠ -1/30 := by norm_num

theorem repeated_multiplier_is_not_simple_detection :
    (1-(1:ℂ))*(3:ℂ)*5=0 ∧ (5:ℂ)≠0 := by norm_num

end RWZ.QNMFloquetResidue
