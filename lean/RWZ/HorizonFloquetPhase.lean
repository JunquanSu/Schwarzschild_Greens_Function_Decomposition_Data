import RWZ.HorizonArcPhysical

/-! Positive spatial winding X(t)=-h+i*t. Exact series phases are proved
first; convergence and physical state equations are discharged separately. -/
namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonFloquetPath (h t : ℝ) : ℂ := (-h:ℝ)+(t:ℂ)*Complex.I

noncomputable def horizonFloquetMultiplier (s : ℂ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*s)

theorem horizon_floquet_path_real (h t : ℝ) : (horizonFloquetPath h t).re = -h := by
  simp [horizonFloquetPath]

theorem horizon_floquet_path_derivative (h t : ℝ) :
    HasDerivAt (horizonFloquetPath h) Complex.I t := by
  unfold horizonFloquetPath
  convert ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add ((-h:ℝ):ℂ) using 1 <;> simp

theorem horizon_floquet_path_period (h t : ℝ) :
    horizonFloquetPath h (t+2*Real.pi) = horizonFloquetPath h t+2*(Real.pi:ℂ)*Complex.I := by
  simp only [horizonFloquetPath,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem horizon_floquet_exp_period (X : ℂ) :
    Complex.exp (X+2*(Real.pi:ℂ)*Complex.I) = Complex.exp X := by
  rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem horizon_floquet_wave_phase (w : ℕ → ℂ) (s X : ℂ) :
    physicalFrobeniusHorizon w s (X+2*(Real.pi:ℂ)*Complex.I) =
      horizonFloquetMultiplier s*physicalFrobeniusHorizon w s X := by
  unfold physicalFrobeniusHorizon horizonFloquetMultiplier
  rw [horizon_floquet_exp_period,show s*(X+2*(Real.pi:ℂ)*Complex.I) =
    s*X+2*(Real.pi:ℂ)*Complex.I*s by ring,Complex.exp_add]
  ring

theorem horizon_floquet_derivative_phase (w : ℕ → ℂ) (s X : ℂ) :
    physicalFrobeniusHorizonState w s (X+2*(Real.pi:ℂ)*Complex.I) =
      horizonFloquetMultiplier s*physicalFrobeniusHorizonState w s X := by
  unfold physicalFrobeniusHorizonState horizonFloquetMultiplier
  rw [horizon_floquet_exp_period,show s*(X+2*(Real.pi:ℂ)*Complex.I) =
    s*X+2*(Real.pi:ℂ)*Complex.I*s by ring,Complex.exp_add]
  ring

/-- At every point of the physical period the input disk contains the point;
the Cauchy majorant is derived from the actual potential, not postulated. -/
theorem horizon_floquet_physical_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (h : ℝ) (hh : 0 < h) (t : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      (∀ j, ‖(horizonArcExpansion p ell hell).w j‖ ≤ C*R^j) ∧
      R*‖-Complex.exp (horizonFloquetPath h t)‖ < 1 := by
  have hz : ‖-Complex.exp (horizonFloquetPath h t)‖ < 1 := by
    simpa [norm_neg,Complex.norm_exp,horizon_floquet_path_real] using
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh))
  obtain ⟨C,R,hC,hR,hb,hdom⟩ := physical_taylor_evaluation_majorant
    (horizon_arc_input_analytic p ell hell) hz
  refine ⟨C,R,hC,hR,?_,hdom⟩
  simpa only [horizon_arc_input_coefficients p ell hell] using hb

/-- Each Euler row is an actual absolutely convergent series at every point
of the period, rather than a totalized divergent tsum. The differential
equation additionally requires the stated nonresonance condition. -/
theorem horizon_floquet_physical_summable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℂ) (h : ℝ) (hh : 0 < h) (t : ℝ) (k : ℕ) :
    Summable (fun m : ℕ => ‖(m:ℂ)^k*physicalFrobeniusCoeff
      (horizonArcExpansion p ell hell).w σ m*(-Complex.exp (horizonFloquetPath h t))^m‖) := by
  obtain ⟨C,R,hC,hR,hw,hdom⟩ := horizon_floquet_physical_majorant p ell hell h hh t
  exact frobenius_euler_weight_summable _ σ hC hR hw k hdom

end RWZ
