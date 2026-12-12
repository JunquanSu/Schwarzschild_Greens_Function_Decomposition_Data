import RWZ.HorizonLowerPropagationEnergy

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_lower_interval_mass_bound {V : ℝ → ℝ} (hVi : Integrable V)
    {A X : ℝ} (hAX : A ≤ X) : (∫ t in A..X, |V t|) ≤ potentialMass V := by
  rw [intervalIntegral.integral_of_le hAX]
  exact setIntegral_le_integral hVi.abs (Eventually.of_forall fun t => abs_nonneg _)

/-- A sharp physical real-axis energy comparison, proved with the actual
integrating factor. The exact continuous L1 potential enters through its
integral rather than a frequency-dependent coarse generator norm. -/
theorem horizon_lower_energy_growth {V : ℝ → ℝ} (hVc : Continuous V) (hVi : Integrable V)
    {s : ℂ} (hs : s ≠ 0) {u v : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v ((s^2+(V x:ℂ))*u x) x)
    (A X : ℝ) (hAX : A ≤ X) :
    horizonLowerEnergy (u X) (v X/s) ≤ horizonLowerEnergy (u A) (v A/s)*
      Real.exp (2 * |s.re| * (X-A)+potentialMass V/‖s‖) := by
  let E := fun t => horizonLowerEnergy (u t) (v t/s)
  let D := fun t => horizonLowerEnergyDerivative s ((V t:ℂ)/s) (u t) (v t/s)
  let c := fun t => 2*|s.re|+|V t|/‖s‖
  let P := fun t => 2 * |s.re| * (t-A)+(∫ r in A..t, |V r|/‖s‖)
  let F := fun t => Real.exp (-P t)*E t
  let G := fun t => Real.exp (-P t)*(D t-c t*E t)
  have hE (t : ℝ) : HasDerivAt E (D t) t :=
    horizon_lower_energy_hasDerivAt (horizon_lower_normalized_state_system hs hu hv t).1
      (horizon_lower_normalized_state_system hs hu hv t).2
  have hP (t : ℝ) : HasDerivAt P (c t) t := by
    simpa [P,c] using (((hasDerivAt_id t).sub_const A).const_mul (2*|s.re|)).add
      ((hVc.abs.div_const ‖s‖).integral_hasStrictDerivAt A t).hasDerivAt
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    convert ((hP t).neg.exp).mul (hE t) using 1
    dsimp [F,G]
    ring
  have hG (t : ℝ) : G t ≤ 0 := by
    have hb := horizon_lower_energy_derivative_bound s ((V t:ℂ)/s) (u t) (v t/s)
    have hd : D t ≤ c t*E t := by
      apply (le_abs_self (D t)).trans
      simpa only [norm_div,Complex.norm_real,Real.norm_eq_abs] using hb
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hd)
  have hanti : AntitoneOn F (Ici A) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici A)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => hG t)
  have hle := hanti (show A ∈ Ici A by simp) hAX hAX
  have hPA : P A = 0 := by simp [P]
  have hFA : F A = E A := by dsimp only [F]; rw [hPA]; simp
  rw [hFA] at hle
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (P X)).le
  have hcompare : E X ≤ E A*Real.exp (P X) := by
    dsimp only [F] at hm
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hm
    simpa only [mul_comm] using hm
  apply hcompare.trans
  apply mul_le_mul_of_nonneg_left _ (horizon_lower_energy_nonnegative _ _)
  apply Real.exp_le_exp.mpr
  dsimp [P]
  rw [intervalIntegral.integral_div]
  exact add_le_add_left (div_le_div_of_nonneg_right (horizon_lower_interval_mass_bound hVi hAX) (norm_nonneg s)) _

/-- The actual globally constructed canonical horizon state instantiates
the sharp comparison with no ODE or propagation premise left to supply. -/
theorem horizon_lower_canonical_energy_growth (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : s ≠ 0) (A X : ℝ) (hAX : A ≤ X) :
    horizonLowerEnergy (canonicalHorizon d s X) (deriv (canonicalHorizon d s) X/s) ≤
      horizonLowerEnergy (canonicalHorizon d s A) (deriv (canonicalHorizon d s) A/s)*
        Real.exp (2 * |s.re| * (X-A)+potentialMass d.V/‖s‖) :=
  horizon_lower_energy_growth d.continuous hVi hs
    (fun t => (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s t).differentiableAt.hasDerivAt)
    (canonical_horizon_ode d s) A X hAX

end RWZ
