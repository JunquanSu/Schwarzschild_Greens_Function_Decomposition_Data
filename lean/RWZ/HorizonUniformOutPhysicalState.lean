import RWZ.HorizonUniformOutState

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonOutSpatialBuffer (A : ℝ) : ℝ := (1-Real.exp A)/4

noncomputable def horizonOutUniformError (W : ℂ → ℂ) (A : ℝ) : ℝ :=
  8*horizonOutCoefficientMass W ((1+Real.exp A)/2)

noncomputable def horizonOutUniformStateError (W : ℂ → ℂ) (A : ℝ) : ℝ :=
  horizonOutUniformError W A*(1+1/horizonOutSpatialBuffer A)

theorem horizon_out_spatial_buffer_positive {A : ℝ} (hA : A < 0) :
    0 < horizonOutSpatialBuffer A := by
  dsimp [horizonOutSpatialBuffer]
  linarith [Real.exp_lt_one_iff.mpr hA]

theorem horizon_out_uniform_error_nonnegative (W : ℂ → ℂ) (A : ℝ) :
    0 ≤ horizonOutUniformError W A := by
  dsimp [horizonOutUniformError,horizonOutCoefficientMass]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (by positivity))

/-- One fixed, explicit constant works on the entire physical left ray
X<=A<0, at every angle of every sufficiently large common circle. The
potential's coefficient mass is proved summable from analyticity. -/
theorem horizon_canonical_out_uniform_left (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖) (X : ℝ) (hXA : X ≤ A) :
    ‖Complex.exp (s*(X:ℂ))*canonicalHorizon d (-s) X-1‖ ≤
        horizonOutUniformError W A/‖s‖ ∧
      ‖Complex.exp (s*(X:ℂ))*deriv (canonicalHorizon d (-s)) X+s‖ ≤
        horizonOutUniformStateError W A := by
  have hX : X < 0 := hXA.trans_lt hA
  have hr := horizon_out_spatial_buffer_positive hA
  have he : Real.exp X ≤ Real.exp A := Real.exp_le_exp.mpr hXA
  have hq1 : (1+Real.exp A)/2 < 1 := by linarith [Real.exp_lt_one_iff.mpr hA]
  have hq : 0 ≤ Real.exp X+2*horizonOutSpatialBuffer A := by positivity
  have hqr : Real.exp X+2*horizonOutSpatialBuffer A ≤ (1+Real.exp A)/2 := by
    dsimp [horizonOutSpatialBuffer]
    linarith
  have hm := horizon_out_coefficient_mass_mono hW hq hqr hq1
  have hE : 8*horizonOutCoefficientMass W (Real.exp X+2*horizonOutSpatialBuffer A) ≤
      horizonOutUniformError W A := mul_le_mul_of_nonneg_left hm (by norm_num)
  have hb := horizon_canonical_out_state_bounds d W hW hdw X hX n hs hr
    (hqr.trans_lt hq1) ((le_max_left _ _).trans hlarge)
    (hE.trans ((le_max_right _ _).trans hlarge))
  refine ⟨hb.1.trans (div_le_div_of_nonneg_right hE (norm_nonneg s)),hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hE (by positivity)

/-- Actual axial RW OUT state, with every analytic/coefficient/canonical
interface discharged. L may be any real value; physical ell>=2 is included. -/
theorem horizon_rw_out_uniform_state (L A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8)
    (hlarge : max 1 (horizonOutUniformError (physicalComplexRW L) A) ≤ ‖s‖)
    (X : ℝ) (hXA : X ≤ A) :
    ‖Complex.exp (s*(X:ℂ))*physicalRWCanonicalHorizon L (-s) X-1‖ ≤
        horizonOutUniformError (physicalComplexRW L) A/‖s‖ ∧
      ‖Complex.exp (s*(X:ℂ))*deriv (physicalRWCanonicalHorizon L (-s)) X+s‖ ≤
        horizonOutUniformStateError (physicalComplexRW L) A :=
  horizon_canonical_out_uniform_left (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl A hA n hs hlarge X hXA

/-- Actual polar Zerilli OUT state, with the same explicit circle sequence
and the same source convention s=-ik. -/
theorem horizon_zerilli_out_uniform_state (lam : ℝ) (hlam : 2 ≤ lam) (A : ℝ) (hA : A < 0)
    {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    (hlarge : max 1 (horizonOutUniformError (physicalComplexZerilli lam) A) ≤ ‖s‖)
    (X : ℝ) (hXA : X ≤ A) :
    ‖Complex.exp (s*(X:ℂ))*physicalZerilliCanonicalHorizon lam hlam (-s) X-1‖ ≤
        horizonOutUniformError (physicalComplexZerilli lam) A/‖s‖ ∧
      ‖Complex.exp (s*(X:ℂ))*deriv (physicalZerilliCanonicalHorizon lam hlam (-s)) X+s‖ ≤
        horizonOutUniformStateError (physicalComplexZerilli lam) A :=
  horizon_canonical_out_uniform_left (physicalZerilliExpansion lam hlam) (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic (by linarith)) rfl A hA n hs hlarge X hXA

end RWZ
