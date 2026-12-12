import RWZ.HorizonFloquetPhase
import RWZ.HorizonMonodromyPhysical

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_floquet_argument (h t : ℝ) :
    horizonPeriodArgument h t = -Complex.exp (horizonFloquetPath h t) := rfl

/-- Both complex spatial derivatives on the entire left half-plane.
Cauchy reconstruction discharges the potential series identity pointwise. -/
theorem horizon_floquet_analytic_system {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 = 0) (s X : ℂ)
    (hs : HorizonNonresonant s) (hX : X.re < 0) :
    HasDerivAt (physicalFrobeniusHorizon (physicalTaylorCoeff f) s)
      (physicalFrobeniusHorizonState (physicalTaylorCoeff f) s X) X ∧
    HasDerivAt (physicalFrobeniusHorizonState (physicalTaylorCoeff f) s)
      ((s^2+f (-Complex.exp X))*physicalFrobeniusHorizon (physicalTaylorCoeff f) s X) X := by
  have hz : ‖-Complex.exp X‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hdom⟩ := physical_taylor_evaluation_majorant hf hz
  have hw0 : physicalTaylorCoeff f 0 = 0 := by simpa [physicalTaylorCoeff] using hf0
  refine ⟨physical_frobenius_horizon_derivative _ s X hC hR hw hdom,?_⟩
  have hd := physical_frobenius_horizon_state_derivative _ s X hw0 hs hC hR hw hdom
  rwa [(physical_taylor_hasSum_unit_disk hf hz).tsum_eq] at hd

theorem horizon_floquet_physical_system (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s X : ℂ) (hs : HorizonNonresonant s) (hX : X.re < 0) :
    HasDerivAt (physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s)
      (physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w s X) X ∧
    HasDerivAt (physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w s)
      ((s^2+horizonArcPotentialSeries p ell (-Complex.exp X))*
        physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s X) X := by
  rw [horizon_arc_input_coefficients]
  apply horizon_floquet_analytic_system (horizon_arc_input_analytic p ell hell) _ s X hs hX
  have hzero := (horizonArcExpansion p ell hell).zero
  rw [horizon_arc_input_coefficients] at hzero
  simpa [physicalTaylorCoeff] using hzero

/-- The denominator s is the SAME for both wave parameters sigma=s,-s. -/
noncomputable def horizonFloquetState (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (h t : ℝ) : RadialState :=
  (physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w σ (horizonFloquetPath h t),
   physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w σ (horizonFloquetPath h t)/s)

theorem horizon_floquet_state_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (hs0 : s ≠ 0) (hσ : HorizonNonresonant σ) (hsq : σ^2 = s^2)
    (h : ℝ) (hh : 0 < h) (t : ℝ) :
    HasDerivAt (fun u => (horizonFloquetState p ell hell s σ h u).1)
      ((Complex.I*s)*(horizonFloquetState p ell hell s σ h t).2) t ∧
    HasDerivAt (fun u => (horizonFloquetState p ell hell s σ h u).2)
      ((Complex.I*s)*(horizonFloquetState p ell hell s σ h t).1+
        horizonMonodromyPerturbation p ell h s t*(horizonFloquetState p ell hell s σ h t).1) t := by
  have hX : (horizonFloquetPath h t).re < 0 := by rw [horizon_floquet_path_real]; linarith
  have hd := horizon_floquet_physical_system p ell hell σ _ hσ hX
  constructor
  · convert hd.1.scomp t (horizon_floquet_path_derivative h t) using 1
    simp only [horizonFloquetState,Function.comp_apply,smul_eq_mul]
    field_simp
    <;> ring
  · convert (hd.2.scomp t (horizon_floquet_path_derivative h t)).div_const s using 1
    simp only [horizonFloquetState,Function.comp_apply,smul_eq_mul,
      horizonMonodromyPerturbation,horizonPeriodPotential,horizonPeriodArgument,horizonFloquetPath,hsq]
    field_simp [hs0]
    <;> ring

theorem horizon_floquet_state_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (hs0 : s ≠ 0) (hσ : HorizonNonresonant σ) (hsq : σ^2 = s^2)
    (h : ℝ) (hh : 0 < h) (t : ℝ) :
    HasDerivAt (horizonFloquetState p ell hell s σ h)
      (horizonMonodromyGenerator (Complex.I*s) (horizonMonodromyPerturbation p ell h s) t
        (horizonFloquetState p ell hell s σ h t)) t := by
  have hd := horizon_floquet_state_rows p ell hell s σ hs0 hσ hsq h hh t
  simpa only [horizon_monodromy_generator_apply] using hd.1.prodMk hd.2

theorem horizon_floquet_state_phase (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (h t : ℝ) :
    horizonFloquetState p ell hell s σ h (t+2*Real.pi) =
      horizonFloquetMultiplier σ • horizonFloquetState p ell hell s σ h t := by
  simp only [horizonFloquetState,horizon_floquet_path_period,horizon_floquet_wave_phase,
    horizon_floquet_derivative_phase,Prod.smul_mk,smul_eq_mul]
  congr 1
  ring

end RWZ
