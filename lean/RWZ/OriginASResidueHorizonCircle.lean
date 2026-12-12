import RWZ.OriginASResidueHorizon

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual derivative/factorial of the analytic source factor. Its
identification with the actual physical circle integral is proved below. -/
noncomputable def originASResidueHorizonCoefficient (ell : ℕ) : ℂ :=
  iteratedDeriv (removableASIndex ell) (originASResidueHorizonNumerator ell) 1/
    ((removableASIndex ell).factorial:ℂ)

theorem origin_as_residue_horizon_taylor_cauchy (ell : ℕ) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    originASResidueHorizonCoefficient ell=
      cauchyPowerSeries (originASResidueHorizonNumerator ell) 1 r (removableASIndex ell) (fun _ => 1) := by
  let R : NNReal := ⟨r,hr.le⟩
  have hd : DifferentiableOn ℂ (originASResidueHorizonNumerator ell) (closedBall 1 (R:ℝ)) := by
    intro z hz
    have hnorm : ‖z-1‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have h0 : z≠0 := by
      intro he
      rw [he,zero_sub,norm_neg,norm_one] at hnorm
      linarith
    exact (origin_as_residue_horizon_analytic ell h0).differentiableAt.differentiableWithinAt
  have hp := hd.hasFPowerSeriesOnBall (R:=R) hr
  have ht := (origin_as_residue_horizon_analytic ell (ρ:=1) (by norm_num)).hasFPowerSeriesAt
  have he := ht.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (removableASIndex ell) (fun _ => 1)) he
  simpa only [originASResidueHorizonCoefficient,FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    one_pow,one_smul] using hc

/-- Exact ACTUAL horizon contour. The coefficient is still unevaluated
here; no CH/CO comparison or Stokes value is assumed from this identity. -/
theorem origin_as_residue_horizon_actual_circle (ell : ℕ) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    (∮ z in C((1:ℂ),r),originASResidueDensity ell z)=
      2*Real.pi*Complex.I*originASResidueHorizonCoefficient ell := by
  have hc := origin_as_residue_horizon_taylor_cauchy ell hr hr1
  rw [cauchyPowerSeries_apply] at hc
  simp only [one_div,smul_eq_mul] at hc
  have hE : (∮ z in C((1:ℂ),r),originASResidueDensity ell z)=
      ∮ z in C((1:ℂ),r), ((z-1)⁻¹)^removableASIndex ell*((z-1)⁻¹*
        originASResidueHorizonNumerator ell z) := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hnorm : ‖z-1‖=r := by simpa only [mem_sphere,dist_eq_norm] using hz
    have h1 : z≠1 := by intro he; rw [he,sub_self,norm_zero] at hnorm; linarith
    have h0 : z≠0 := by intro he; rw [he,zero_sub,norm_neg,norm_one] at hnorm; linarith
    rw [origin_as_residue_horizon_density ell h0 h1,pow_succ,div_eq_mul_inv,mul_inv_rev,←inv_pow]
    ring
  rw [hE,hc]
  have hπ : (2*Real.pi*Complex.I:ℂ)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [←mul_assoc,mul_inv_cancel₀ hπ,one_mul]

end RWZ
