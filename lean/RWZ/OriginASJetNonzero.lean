import RWZ.OriginASJet

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual singular initial state is frozen at AS while frequency varies.
Its W=4 is derived from the actual physical lifted basis. -/
theorem origin_as_actual_singular_derivative (first : Bool) (L : ℝ) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L (originASGamma L) 0) :
    HasDerivAt (fun ν => if first then
      (physicalOriginOrbitPropagator L ν w0 (2*π) (physicalOriginOrbitSingularState L (originASGamma L) w0 0)).2
      else (physicalOriginOrbitPropagator L ν w0 (2*π) (physicalOriginOrbitSingularState L (originASGamma L) w0 0)).1)
      (((π:ℂ)*I*originASGamma L)*
        (if first then (physicalOriginOrbitRegularState L (originASGamma L) w0 0).2
          else (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1)) (originASGamma L) := by
  have hW := physical_origin_orbit_wronskian L (originASGamma L) (originASGamma L) w0 0
    (by norm_num) (by norm_num [mem_closedBall]) hw
  have hW' : wronskian (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1
      (physicalOriginOrbitRegularState L (originASGamma L) w0 0).2
      (physicalOriginOrbitSingularState L (originASGamma L) w0 0).1
      (physicalOriginOrbitSingularState L (originASGamma L) w0 0).2 = 4 := by
    simpa only [physicalOriginOrbitRegularState,physicalOriginOrbitSingularState,
      physicalOriginOrbitArgument,Complex.ofReal_zero,mul_zero,add_zero] using hW
  have hd := origin_as_actual_circuit_derivative first L w0 hw
    (physicalOriginOrbitSingularState L (originASGamma L) w0 0)
  simpa only [hW',div_self (by norm_num : (4:ℂ)≠0),mul_one] using hd

/-- An actual nonzero physical monodromy derivative at AS. No global
cut-strength/path identification is inferred from this local result. -/
theorem origin_as_actual_first_jet_nonzero (L : ℝ) (w0 : ℂ) (hγ : originASGamma L ≠ 0)
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L (originASGamma L) 0) :
    deriv (fun ν =>
      (physicalOriginOrbitPropagator L ν w0 (2*π) (physicalOriginOrbitSingularState L (originASGamma L) w0 0)).1)
      (originASGamma L) ≠ 0 := by
  have hd := (origin_as_actual_singular_derivative false L w0 hw).deriv
  simp only [Bool.false_eq_true,if_false] at hd
  rw [hd]
  have hF := (physical_origin_orbit_domain L (originASGamma L) (originASGamma L) w0 0
    (by norm_num) (by norm_num [mem_closedBall]) hw).2.2
  have hF' : (physicalOriginOrbitRegularState L (originASGamma L) w0 0).1 ≠ 0 := by
    simpa only [physicalOriginOrbitRegularState,physicalOriginOrbitArgument,Complex.ofReal_zero,
      mul_zero,add_zero,physicalOriginRegularLift] using hF
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero) hγ) hF'

theorem origin_as_physical_ell_jet_nonzero (ell : ℕ) (hell : 2 ≤ ell) (w0 : ℂ)
    (hw : ‖Complex.exp w0‖ < physicalOriginFrequencyRadius (multipoleL ell) (originASGamma (multipoleL ell)) 0) :
    deriv (fun ν => (physicalOriginOrbitPropagator (multipoleL ell) ν w0 (2*π)
      (physicalOriginOrbitSingularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0)).1)
      (originASGamma (multipoleL ell)) ≠ 0 := by
  have hn : originASGamma (multipoleL ell) ≠ 0 := by
    intro h
    have hp := origin_as_gamma_positive ell hell
    simp [h] at hp
  exact origin_as_actual_first_jet_nonzero (multipoleL ell) w0 hn hw

/-- There is always a genuine nonzero physical circle; the nonzero
derivative result is not vacuous at an unachievable radius. -/
theorem origin_as_physical_circle_exists (L : ℝ) :
    ∃ w0 : ℂ, ‖Complex.exp w0‖ < physicalOriginFrequencyRadius L (originASGamma L) 0 := by
  let r := physicalOriginFrequencyRadius L (originASGamma L) 0
  have hr : 0 < r := physical_origin_frequency_radius_pos L (originASGamma L) 0
  have hp : ((r/2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨Complex.log ((r/2:ℝ):ℂ),?_⟩
  rw [Complex.exp_log hp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/2)]
  change r/2 < r
  linarith

/-- Actual physical AS circuit is identity, with a nonzero frequency
derivative on an actual physical initial state, for EVERY ell>=2. -/
theorem origin_as_physical_identity_nonzero_jet (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ w0 : ℂ,
      (∀ v : RadialState, physicalOriginOrbitPropagator (multipoleL ell) (originASGamma (multipoleL ell))
        w0 (2*π) v = v) ∧
      deriv (fun ν => (physicalOriginOrbitPropagator (multipoleL ell) ν w0 (2*π)
        (physicalOriginOrbitSingularState (multipoleL ell) (originASGamma (multipoleL ell)) w0 0)).1)
        (originASGamma (multipoleL ell)) ≠ 0 := by
  obtain ⟨w0,hw⟩ := origin_as_physical_circle_exists (multipoleL ell)
  refine ⟨w0,?_,origin_as_physical_ell_jet_nonzero ell hell w0 hw⟩
  intro v
  exact physical_origin_orbit_exceptional_identity (multipoleL ell) (originASGamma (multipoleL ell)) w0 0
    (by norm_num) (by simp [originASGamma]) hw v

end RWZ
