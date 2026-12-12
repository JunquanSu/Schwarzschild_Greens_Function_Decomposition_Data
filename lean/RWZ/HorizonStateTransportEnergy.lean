import RWZ.HorizonStateTransportZero
import Mathlib.MeasureTheory.Group.Integral

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_state_transport_reflected_mass (V : ℝ → ℝ) :
    potentialMass (fun t => V (-t)) = potentialMass V :=
  integral_neg_eq_self (fun t => |V t|) volume

/-- The already proved forward energy comparison extends to both spatial
directions by the actual reflected ODE, including the derivative-row sign. -/
theorem horizon_state_transport_energy_growth {V : ℝ → ℝ} (hVc : Continuous V) (hVi : Integrable V)
    {s : ℂ} (hs : s ≠ 0) {u v : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v ((s^2+(V x:ℂ))*u x) x) (A X : ℝ) :
    horizonLowerEnergy (u X) (v X/s) ≤ horizonLowerEnergy (u A) (v A/s)*
      Real.exp (2*|s.re| * |X-A|+potentialMass V/‖s‖) := by
  by_cases hAX : A ≤ X
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hAX)] using
      horizon_lower_energy_growth hVc hVi hs hu hv A X hAX
  · let U := fun t : ℝ => u (-t)
    let J := fun t : ℝ => -v (-t)
    have hU (t : ℝ) : HasDerivAt U (J t) t := by
      simpa only [U,J,Function.comp_apply,neg_smul,one_smul] using
        (hu (-t)).scomp t (hasDerivAt_id t).neg
    have hJ (t : ℝ) : HasDerivAt J ((s^2+(V (-t):ℂ))*U t) t := by
      simpa only [U,J,Function.comp_apply,neg_smul,one_smul,neg_neg] using
        ((hv (-t)).scomp t (hasDerivAt_id t).neg).neg
    have hg := horizon_lower_energy_growth (show Continuous (fun t => V (-t)) by fun_prop)
      hVi.comp_neg hs hU hJ (-A) (-X) (by linarith)
    have hgeom : -X-(-A) = |X-A| := by rw [abs_of_neg (by linarith : X-A<0)]; ring
    simpa only [U,J,neg_neg,neg_div,horizonLowerEnergy,Complex.normSq_neg,
      horizon_state_transport_reflected_mass,hgeom] using hg

theorem horizon_state_transport_canonical_energy (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (s : ℂ) (hs : s ≠ 0) (A X : ℝ) :
    horizonLowerEnergy (canonicalHorizon d s X) (deriv (canonicalHorizon d s) X/s) ≤
      horizonLowerEnergy (canonicalHorizon d s A) (deriv (canonicalHorizon d s) A/s)*
        Real.exp (2*|s.re| * |X-A|+potentialMass d.V/‖s‖) :=
  horizon_state_transport_energy_growth d.continuous hVi hs
    (fun t => (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s t).differentiableAt.hasDerivAt)
    (canonical_horizon_ode d s) A X

/-- Actual normalized max-state transport for arbitrary finite real points. -/
theorem horizon_state_transport_physical_norm (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : s ≠ 0) (A X : ℝ) :
    ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤
      sqrt 2*‖horizonFloquetCanonicalState p ell hell s s A‖*
        Real.exp (|s.re| * |X-A|+potentialMass (physicalPotential p ell)/(2*‖s‖)) := by
  apply horizon_state_transport_norm_of_energy
  have he := horizon_state_transport_canonical_energy (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) s hs A X
  rw [horizon_state_bounds_expansion_potential] at he
  convert he using 1
  congr 2
  field_simp
  <;> ring

end RWZ
