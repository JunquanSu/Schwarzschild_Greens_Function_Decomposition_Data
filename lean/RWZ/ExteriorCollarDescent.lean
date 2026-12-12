import RWZ.ExteriorCollarFrequency
import RWZ.HorizonMonodromyEnergy

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def descentPoint (h B sig t : ℝ) : ℂ := base h B sig-ExteriorJost.speed sig*(t:ℂ)
noncomputable def descentPotential (p : Parity) (ell : ℕ) (h B sig t : ℝ) : ℂ :=
  exteriorPotential p ell (descentPoint h B sig t)
noncomputable def descentWeight (p : Parity) (ell : ℕ) (h B sig : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  ExteriorJost.speed sig*descentPotential p ell h B sig t/s
noncomputable def descentK (s : ℂ) (sig : ℝ) : ℂ := ExteriorJost.speed sig*s

theorem descent_point_re (h B sig t : ℝ) : (descentPoint h B sig t).re = h := by
  simp [descentPoint,base,ExteriorJost.speed,Complex.mul_re,Complex.mul_im]

theorem descent_potential_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B sig : ℝ) : Continuous (descentPotential p ell h B sig) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp : descentPoint h B sig t ∈ exteriorAnalyticDomain := by
    left
    change 0 < (descentPoint h B sig t).re
    rwa [descent_point_re]
  exact ContinuousAt.comp (f := fun t : ℝ => descentPoint h B sig t)
    (exterior_potential_analytic p ell hell _ hp).continuousAt (by unfold descentPoint; fun_prop)

theorem descent_weight_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B sig : ℝ) (s : ℂ) : Continuous (descentWeight p ell h B sig s) :=
  (continuous_const.mul (descent_potential_continuous p ell hell hh B sig)).div_const s

noncomputable def farState (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) : RadialState :=
  (farJost p ell h B eta sig s 0,farPrime p ell h B eta sig s 0/(-s))

/-- Actual finite Peano--Baker propagation, initialized by the actual
ordered tilted-ray Jost. The second row is normalized by minus s. -/
noncomputable def descentState (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  propagationSeries (horizonMonodromyGenerator (descentK s sig) (descentWeight p ell h B sig s)) t
    (farState p ell h B eta sig s)

theorem descent_initial (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) :
    descentState p ell h B eta sig s 0 = farState p ell h B eta sig s := by
  simp only [descentState,propagation_series_initial,ContinuousLinearMap.id_apply]

theorem descent_state_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (B eta sig : ℝ) (s : ℂ) (t : ℝ) :
    HasDerivAt (descentState p ell h B eta sig s)
      (descentK s sig*(descentState p ell h B eta sig s t).2,
       descentK s sig*(descentState p ell h B eta sig s t).1+
       descentWeight p ell h B sig s t*(descentState p ell h B eta sig s t).1) t := by
  exact (propagation_action_derivative (horizon_monodromy_generator_continuous _
    (descent_weight_continuous p ell hell hh B sig s)) (farState p ell h B eta sig s) t).congr_deriv
      (horizon_monodromy_generator_apply _ _ _ _)

theorem descent_energy (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h T : ℝ} (hh : 0 < h) (hT : 0 ≤ T) (B eta sig : ℝ) (s : ℂ) :
    horizonLowerEnergy (descentState p ell h B eta sig s T).1 (descentState p ell h B eta sig s T).2 ≤
      horizonLowerEnergy (farState p ell h B eta sig s).1 (farState p ell h B eta sig s).2*
        Real.exp (2*|(descentK s sig).re| *T+∫ t in (0:ℝ)..T, ‖descentWeight p ell h B sig s t‖) :=
  horizon_monodromy_propagator_energy _ (descent_weight_continuous p ell hell hh B sig s)
    (farState p ell h B eta sig s) T hT

end RWZ.ExteriorCollar
