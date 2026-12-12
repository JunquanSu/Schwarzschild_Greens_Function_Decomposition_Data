import RWZ.NIADensityAlgebra
import RWZ.PhysicalHorizonDisk

namespace RWZ
open Real Complex Set Filter FormalMultilinearSeries
open scoped Topology ComplexConjugate

/-- Conjugacy of the ACTUAL physical Lambert branch, by its constructed
fixed-point uniqueness on the disk, not a replacement inverse premise. -/
theorem nia_density_lambert_conjugate (z : ℂ) (hz : ‖z‖ < 1) :
    physicalLambertT (conj z)=conj (physicalLambertT z) := by
  have ht := (physical_lambert_fixed z hz).2
  apply (physical_lambert_unique (conj z) (conj (physicalLambertT z))
    (by simpa using hz) (by simpa using ht.trans hz.le) ?_).symm
  have he := congrArg (conj : ℂ → ℂ) (physical_lambert_fixed z hz).1
  simpa only [map_mul,←Complex.exp_conj,map_sub,map_one] using he

theorem nia_density_rho_conjugate (z : ℂ) (hz : ‖z‖ < 1) :
    physicalComplexRho (conj z)=conj (physicalComplexRho z) := by
  simp only [physicalComplexRho,nia_density_lambert_conjugate z hz,map_sub,map_one]

theorem nia_density_rw_source_conjugate (L : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    physicalComplexRW L (conj z)=conj (physicalComplexRW L z) := by
  simp [physicalComplexRW,complexRWPotential,nia_density_rho_conjugate z hz,map_ofNat]

theorem nia_density_zerilli_source_conjugate (lam : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    physicalComplexZerilli lam (conj z)=conj (physicalComplexZerilli lam z) := by
  simp [physicalComplexZerilli,complexZerilliPotential,nia_density_rho_conjugate z hz,map_ofNat]

/-- Actual Taylor coefficients are conjugate-real: conjugate the convergent
Taylor series and use uniqueness of its formal coefficients. No coefficient
reality or boundary-mode premise is supplied for the physical instances. -/
theorem nia_density_taylor_real {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hc : ∀ z : ℂ, ‖z‖ < 1 → f (conj z)=conj (f z)) (n : ℕ) :
    conj (physicalTaylorCoeff f n)=physicalTaylorCoeff f n := by
  have hp : HasFPowerSeriesAt f (ofScalars ℂ (physicalTaylorCoeff f)) 0 := by
    simpa only [physicalTaylorCoeff,div_eq_mul_inv,mul_comm] using
      (hf 0 (Metric.mem_ball_self (by norm_num : (0:ℝ)<1))).hasFPowerSeriesAt
  have hq : HasFPowerSeriesAt f (ofScalars ℂ (fun m => conj (physicalTaylorCoeff f m))) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
    have hn : ‖z‖ < 1 := by simpa using hz
    have ht := Complex.hasSum_conj'.mpr (physical_taylor_hasSum_unit_disk hf
      (z:=conj z) (by simpa using hn))
    rw [hc z hn,Complex.conj_conj] at ht
    simpa only [map_mul,map_pow,Complex.conj_conj,coeff_ofScalars,smul_eq_mul,zero_add,mul_comm] using ht
  have he := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n)
    (hp.eq_formalMultilinearSeries hq)
  simpa only [coeff_ofScalars] using he.symm

theorem nia_density_rw_coeff_real (L : ℝ) (n : ℕ) :
    conj (physicalRWCoeff L n)=physicalRWCoeff L n :=
  nia_density_taylor_real (physical_complex_rw_analytic L) (nia_density_rw_source_conjugate L) n

theorem nia_density_zerilli_coeff_real (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    conj (physicalZerilliCoeff lam n)=physicalZerilliCoeff lam n :=
  nia_density_taylor_real (physical_complex_zerilli_analytic hlam) (nia_density_zerilli_source_conjugate lam) n

theorem nia_density_expansion_coeff_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) :
    conj ((horizonUpperModesExpansion p ell hell).w n)=(horizonUpperModesExpansion p ell hell).w n := by
  cases p with
  | axial => exact nia_density_rw_coeff_real _ n
  | polar => exact nia_density_zerilli_coeff_real _ (by have := horizon_mode_lambda_bound ell hell; linarith) n

end RWZ
