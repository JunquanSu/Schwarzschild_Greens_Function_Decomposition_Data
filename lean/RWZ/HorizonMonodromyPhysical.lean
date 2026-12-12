import RWZ.HorizonMonodromyEnergy

/-! Actual physical horizon-period propagation bound. The path is
X(t)=-h+i*t, with normalized state (u,u_X/s); k=i*s and perturbation i*Q/s.
Identifying the exact canonical Floquet eigenvectors is a separate step. -/
namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonMonodromyPerturbation (p : Parity) (ell : ℕ) (h : ℝ) (s : ℂ)
    (t : ℝ) : ℂ := Complex.I*horizonPeriodPotential p ell h t/s

noncomputable def horizonMonodromyOperator (p : Parity) (ell : ℕ) (h : ℝ) (s : ℂ) :
    RadialState →L[ℂ] RadialState :=
  propagationSeries (horizonMonodromyGenerator (Complex.I*s)
    (horizonMonodromyPerturbation p ell h s)) (2*π)

theorem horizon_monodromy_perturbation_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (h : ℝ) (hh : 0 < h) (s : ℂ) : Continuous (horizonMonodromyPerturbation p ell h s) := by
  unfold horizonMonodromyPerturbation
  exact (continuous_const.mul (horizon_period_potential_continuous p ell hell hh)).div_const s

/-- The actual physical finite-period propagation estimate has a constant
independent of h and s. The C/h input is proved for the actual potential.
There is no state/matching/monodromy norm premise in this statement. -/
theorem horizon_monodromy_physical_energy (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℂ, s ≠ 0 → ∀ v : RadialState,
      horizonLowerEnergy (horizonMonodromyOperator p ell h s v).1
        (horizonMonodromyOperator p ell h s v).2 ≤
      horizonLowerEnergy v.1 v.2*Real.exp (4*π*|s.im|+K/(‖s‖*h)) := by
  obtain ⟨K,hK,hb⟩ := horizon_period_physical_integral p ell hell
  refine ⟨K,hK,?_⟩
  intro h hh hh1 s hs v
  have hint : (∫ t in (0:ℝ)..2*π, ‖horizonMonodromyPerturbation p ell h s t‖) ≤ K/(‖s‖*h) := by
    simp_rw [horizonMonodromyPerturbation,norm_div,norm_mul,Complex.norm_I,one_mul]
    rw [intervalIntegral.integral_div]
    calc
      _ ≤ (K/h)/‖s‖ := div_le_div_of_nonneg_right (hb h hh hh1).2 (norm_nonneg s)
      _ = _ := by rw [div_div,mul_comm h ‖s‖]
  have he := horizon_monodromy_propagator_energy (Complex.I*s)
    (horizon_monodromy_perturbation_continuous p ell hell h hh s) v (2*π) (by positivity)
  change horizonLowerEnergy (horizonMonodromyOperator p ell h s v).1
    (horizonMonodromyOperator p ell h s v).2 ≤ _ at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (horizon_lower_energy_nonnegative _ _)
  apply Real.exp_le_exp.mpr
  have hre : |(Complex.I*s).re| = |s.im| := by simp [Complex.mul_re]
  rw [hre]
  linarith

end RWZ
