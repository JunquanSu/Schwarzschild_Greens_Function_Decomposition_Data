import RWZ.PhysicalCoefficients
import RWZ.PhysicalFrobeniusHorizonResidue

namespace RWZ
open Complex Filter Set Metric
open scoped Topology

/-- Cauchy supplies a majorant whose convergence disk contains the specified
point. This removes the arbitrary smaller germ radius from physical uses. -/
theorem physical_taylor_evaluation_majorant {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      (∀ j : ℕ, ‖physicalTaylorCoeff f j‖ ≤ C*R^j) ∧ R*‖z‖ < 1 := by
  obtain ⟨r,hzr,hr1⟩ := exists_between hz
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  let A := (2*Real.pi)⁻¹*(∫ t in (0:ℝ)..2*Real.pi, ‖f (circleMap 0 r t)‖)
  refine ⟨|A|+1,r⁻¹,by positivity,inv_pos.mpr hr,?_,?_⟩
  · intro j
    rw [physical_taylor_normalizations]
    apply (horizon_taylor_average_bound hf hr hr1 j).trans
    have hA : A ≤ |A|+1 := (le_abs_self A).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hA
      (pow_nonneg (inv_pos.mpr hr).le j)
  · calc
      _ < r⁻¹*r := mul_lt_mul_of_pos_left hzr (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'

/-- All Euler rows of the constructed family are differentiable throughout
the actual input's disk, including parameters assigned values at resonance.
The unregularized ODE still requires nonresonance separately. -/
theorem physical_frobenius_euler_analytic_unit_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (s : ℂ) (k : ℕ) :
    AnalyticOnNhd ℂ (physicalFrobeniusEulerSum (physicalTaylorCoeff f) s k) (ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant hf (by simpa using hz)
  exact (physical_frobenius_euler_differentiable (physicalTaylorCoeff f) s hC hR hw k hzR).differentiableWithinAt

theorem physical_rw_frobenius_unit_disk (L : ℝ) (s : ℂ) (k : ℕ) :
    AnalyticOnNhd ℂ (physicalFrobeniusEulerSum (physicalRWCoeff L) s k) (ball 0 1) :=
  physical_frobenius_euler_analytic_unit_disk (physical_complex_rw_analytic L) s k

theorem physical_zerilli_frobenius_unit_disk {lam : ℝ} (hlam : 0 < lam) (s : ℂ) (k : ℕ) :
    AnalyticOnNhd ℂ (physicalFrobeniusEulerSum (physicalZerilliCoeff lam) s k) (ball 0 1) :=
  physical_frobenius_euler_analytic_unit_disk (physical_complex_zerilli_analytic hlam) s k

theorem physical_taylor_hasSum_unit_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => physicalTaylorCoeff f j*z^j) (f z) := by
  have ht := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
    (show z ∈ ball (0:ℂ) 1 by simpa using hz)
  convert ht using 1
  ext j
  simp [physicalTaylorCoeff,smul_eq_mul,mul_comm,mul_left_comm]

/-- The classical two-row radial system holds at each X<0, using a Cauchy
majorant chosen around that evaluation point rather than one smaller disk. -/
theorem physical_frobenius_horizon_system_left {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 = 0) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0) (X : ℝ) (hX : X < 0) :
    HasDerivAt (fun Y : ℝ => physicalFrobeniusHorizon (physicalTaylorCoeff f) s Y)
      (physicalFrobeniusHorizonState (physicalTaylorCoeff f) s X) X ∧
    HasDerivAt (fun Y : ℝ => physicalFrobeniusHorizonState (physicalTaylorCoeff f) s Y)
      ((s^2+f (-Complex.exp (X:ℂ)))*physicalFrobeniusHorizon (physicalTaylorCoeff f) s X) X := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant hf hz
  have hw0 : physicalTaylorCoeff f 0 = 0 := by simpa [physicalTaylorCoeff] using hf0
  refine ⟨(physical_frobenius_horizon_derivative _ s X hC hR hw hzR).comp_ofReal,?_⟩
  have hd := (physical_frobenius_horizon_state_derivative _ s X hw0 hs hC hR hw hzR).comp_ofReal
  rw [(physical_taylor_hasSum_unit_disk hf hz).tsum_eq] at hd
  exact hd

/-- Whole negative-halfline identification with the constructed global
Jost solution. Analyticity of the input is discharged for both actual
potentials below; no assumed solution or asymptotic bound occurs here. -/
theorem physical_frobenius_jost_identification_left {f : ℂ → ℂ} (V : ℝ → ℝ)
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 = 0)
    (hV : MeasureTheory.Integrable V) (hVc : Continuous V)
    (hsource : ∀ X : ℝ, X < 0 → f (-Complex.exp (X:ℂ)) = (V X:ℂ))
    (s : ℂ) (hs : 0 < s.re) (hlarge : potentialMass V < ‖s‖) :
    EqOn (fun X : ℝ => physicalFrobeniusHorizon (physicalTaylorCoeff f) s X)
      (complexHorizonIN V s) (Iio 0) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hnon (m : ℕ) (hm : 0 < m) : (m:ℂ)+2*s ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    have hn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  let H := fun X : ℝ => physicalFrobeniusHorizon (physicalTaylorCoeff f) s X
  let J := fun X : ℝ => physicalFrobeniusHorizonState (physicalTaylorCoeff f) s X
  have hd (X : ℝ) (hX : X < 0) : HasDerivAt H (J X) X :=
    (physical_frobenius_horizon_system_left hf hf0 s hnon X hX).1
  have hJ (X : ℝ) (hX : X < 0) : HasDerivAt J ((s^2+(V X:ℂ))*H X) X := by
    have hh := (physical_frobenius_horizon_system_left hf hf0 s hnon X hX).2
    rwa [hsource X hX] at hh
  obtain ⟨C,R,hC,hR,hw,_⟩ := physical_taylor_evaluation_majorant hf (z := 0) (by simp)
  apply complex_horizon_in_ode_unique_left hs hV hlarge hVc 0
  · intro X hX
    exact (hd X hX).differentiableAt.hasDerivAt
  · intro X hX
    apply (hJ X hX).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact (hd Y hY).deriv
  · exact physical_frobenius_horizon_unit _ s hC hR hw
  · have hu := physical_frobenius_horizon_state_unit _ s hs0 hC hR hw
    apply hu.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with X hX
    rw [(hd X hX).deriv]

theorem physical_rw_jost_identification_left (L : ℝ) (hL : 6 ≤ L) (s : ℂ)
    (hs : 0 < s.re) (hlarge : potentialMass (physicalRW L) < ‖s‖) :
    EqOn (fun X : ℝ => physicalFrobeniusHorizon (physicalRWCoeff L) s X)
      (complexHorizonIN (physicalRW L) s) (Iio 0) := by
  apply physical_frobenius_jost_identification_left (physicalRW L)
    (physical_complex_rw_analytic L) _ (physical_rw_integrable hL) (physical_rw_continuous L)
    _ s hs hlarge
  · simpa [physicalRWCoeff,physicalTaylorCoeff] using physical_rw_coeff_zero L
  · intro X hX
    simpa only [Complex.ofReal_exp] using physical_complex_rw_source L X hX

theorem physical_zerilli_jost_identification_left {lam : ℝ} (hlam : 2 ≤ lam) (s : ℂ)
    (hs : 0 < s.re) (hlarge : potentialMass (physicalZerilli lam) < ‖s‖) :
    EqOn (fun X : ℝ => physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X)
      (complexHorizonIN (physicalZerilli lam) s) (Iio 0) := by
  have hp : 0 < lam := by linarith
  apply physical_frobenius_jost_identification_left (physicalZerilli lam)
    (physical_complex_zerilli_analytic hp) _ (physical_zerilli_integrable hlam)
    (physical_zerilli_continuous hlam) _ s hs hlarge
  · simpa [physicalZerilliCoeff,physicalTaylorCoeff] using physical_zerilli_coeff_zero lam
  · intro X hX
    simpa only [Complex.ofReal_exp] using physical_complex_zerilli_source lam X hp hX

/-- At every actual source point X<0, not just an unspecified small germ. -/
theorem physical_rw_horizon_meromorphic_left (L : ℝ) (N : ℕ) (hN : 0 < N)
    (X : ℝ) (hX : X < 0) :
    MeromorphicAt (fun s => physicalFrobeniusHorizon (physicalRWCoeff L) s X) (-(N:ℂ)/2) := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant (physical_complex_rw_analytic L) hz
  exact physical_frobenius_horizon_meromorphic (physicalRWCoeff L) N X
    (physical_rw_coeff_zero L) hN hC hR hw hzR

theorem physical_zerilli_horizon_meromorphic_left {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (hN : 0 < N) (X : ℝ) (hX : X < 0) :
    MeromorphicAt (fun s => physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X) (-(N:ℂ)/2) := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant
    (physical_complex_zerilli_analytic hlam) hz
  exact physical_frobenius_horizon_meromorphic (physicalZerilliCoeff lam) N X
    (physical_zerilli_coeff_zero lam) hN hC hR hw hzR

/-- Actual axial radial residue/Jost identity on the WHOLE X<0 interval.
The positive reflected Jost family retains its explicit global mass domain. -/
theorem physical_rw_horizon_residue_left (L : ℝ) (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hlarge : potentialMass (physicalRW L) < ‖(N:ℂ)/2‖) (X : ℝ) (hX : X < 0) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalRWCoeff L) s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue (physicalRWCoeff L) N*
        complexHorizonIN (physicalRW L) ((N:ℂ)/2) X)) := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant (physical_complex_rw_analytic L) hz
  have hr := physical_frobenius_horizon_residue (physicalRWCoeff L) N X
    (physical_rw_coeff_zero L) hN hC hR hw hzR
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  have he := physical_rw_jost_identification_left L hL ((N:ℂ)/2) hs hlarge hX
  dsimp only at he
  rwa [he] at hr

theorem physical_zerilli_horizon_residue_left {lam : ℝ} (hlam : 2 ≤ lam) (N : ℕ) (hN : 0 < N)
    (hlarge : potentialMass (physicalZerilli lam) < ‖(N:ℂ)/2‖) (X : ℝ) (hX : X < 0) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue (physicalZerilliCoeff lam) N*
        complexHorizonIN (physicalZerilli lam) ((N:ℂ)/2) X)) := by
  have hp : 0 < lam := by linarith
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hzR⟩ := physical_taylor_evaluation_majorant
    (physical_complex_zerilli_analytic hp) hz
  have hr := physical_frobenius_horizon_residue (physicalZerilliCoeff lam) N X
    (physical_zerilli_coeff_zero lam) hN hC hR hw hzR
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  have he := physical_zerilli_jost_identification_left hlam ((N:ℂ)/2) hs hlarge hX
  dsimp only at he
  rwa [he] at hr

end RWZ
