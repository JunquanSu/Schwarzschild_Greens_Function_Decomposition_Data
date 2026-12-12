import RWZ.HorizonFloquetAnchor

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Zero-initial energy proves uniqueness for the already constructed
Peano--Baker propagator. No eigenbasis defines this operator. -/
theorem horizon_floquet_propagation_unique (k : ℂ) {w : ℝ → ℂ} (hw : Continuous w)
    {q p : ℝ → ℂ} (hq : ∀ t, HasDerivAt q (k*p t) t)
    (hp : ∀ t, HasDerivAt p (k*q t+w t*q t) t) (T : ℝ) (hT : 0 ≤ T) :
    propagationSeries (horizonMonodromyGenerator k w) T (q 0,p 0) = (q T,p T) := by
  let U := fun t => propagationSeries (horizonMonodromyGenerator k w) t (q 0,p 0)
  let dq := fun t => q t-(U t).1
  let dp := fun t => p t-(U t).2
  have hU (t : ℝ) : HasDerivAt U (k*(U t).2,k*(U t).1+w t*(U t).1) t := by
    simpa only [horizon_monodromy_generator_apply] using
      propagation_action_derivative (horizon_monodromy_generator_continuous k hw) (q 0,p 0) t
  have hdq (t : ℝ) : HasDerivAt dq (k*dp t) t := by
    convert (hq t).sub (hU t).fst using 1
    dsimp only [dp]
    ring
  have hdp (t : ℝ) : HasDerivAt dp (k*dq t+w t*dq t) t := by
    convert (hp t).sub (hU t).snd using 1
    dsimp only [dq]
    ring
  have he := horizon_monodromy_energy_growth k hw hdq hdp T hT
  have hz : dq 0 = 0 ∧ dp 0 = 0 := by
    simp [dq,dp,U,propagation_series_initial]
  rw [hz.1,hz.2] at he
  simp only [horizonLowerEnergy,Complex.normSq_zero,zero_add,zero_mul] at he
  have hqz : dq T = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (dq T),Complex.normSq_nonneg (dp T)])
  have hpz : dp T = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg (dq T),Complex.normSq_nonneg (dp T)])
  apply Prod.ext
  · exact (sub_eq_zero.mp hqz).symm
  · exact (sub_eq_zero.mp hpz).symm

/-- Actual physical initial state, actual physical path and actual
propagationSeries. Every state equation is discharged by convergent series. -/
theorem horizon_floquet_actual_propagation (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (hs0 : s ≠ 0) (hσ : HorizonNonresonant σ) (hsq : σ^2 = s^2)
    (h : ℝ) (hh : 0 < h) (T : ℝ) (hT : 0 ≤ T) :
    propagationSeries (horizonMonodromyGenerator (Complex.I*s)
      (horizonMonodromyPerturbation p ell h s)) T
      (horizonFloquetCanonicalState p ell hell s σ (-h)) = horizonFloquetState p ell hell s σ h T := by
  have he := horizon_floquet_propagation_unique (Complex.I*s)
    (horizon_monodromy_perturbation_continuous p ell hell h hh s)
    (fun t => (horizon_floquet_state_rows p ell hell s σ hs0 hσ hsq h hh t).1)
    (fun t => (horizon_floquet_state_rows p ell hell s σ hs0 hσ hsq h hh t).2) T hT
  simpa only [Prod.mk.eta,horizon_floquet_actual_anchor p ell hell s σ hσ h hh] using he

theorem horizon_floquet_canonical_eigenstate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (hs0 : s ≠ 0) (hσ : HorizonNonresonant σ) (hsq : σ^2 = s^2)
    (h : ℝ) (hh : 0 < h) :
    horizonMonodromyOperator p ell h s (horizonFloquetCanonicalState p ell hell s σ (-h)) =
      horizonFloquetMultiplier σ • horizonFloquetCanonicalState p ell hell s σ (-h) := by
  have he := horizon_floquet_actual_propagation p ell hell s σ hs0 hσ hsq h hh
    (2*Real.pi) (by positivity)
  have hphase := horizon_floquet_state_phase p ell hell s σ h 0
  simp only [zero_add,horizon_floquet_actual_anchor p ell hell s σ hσ h hh] at hphase
  exact he.trans hphase

theorem horizon_floquet_eigenstate_plus (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (h : ℝ) (hh : 0 < h) :
    horizonMonodromyOperator p ell h s (horizonFloquetCanonicalState p ell hell s s (-h)) =
      horizonFloquetMultiplier s • horizonFloquetCanonicalState p ell hell s s (-h) :=
  horizon_floquet_canonical_eigenstate p ell hell s s hs0 hs rfl h hh

theorem horizon_floquet_eigenstate_minus (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hms : HorizonNonresonant (-s)) (h : ℝ) (hh : 0 < h) :
    horizonMonodromyOperator p ell h s (horizonFloquetCanonicalState p ell hell s (-s) (-h)) =
      horizonFloquetMultiplier (-s) • horizonFloquetCanonicalState p ell hell s (-s) (-h) :=
  horizon_floquet_canonical_eigenstate p ell hell s (-s) hs0 hms (neg_sq s) h hh

end RWZ
