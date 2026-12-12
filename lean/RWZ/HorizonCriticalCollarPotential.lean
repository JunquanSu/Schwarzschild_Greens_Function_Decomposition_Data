import RWZ.HorizonCriticalCollarGeometry

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonCriticalPotential (ell : ℕ) (X : ℂ) : ℂ :=
  physicalComplexRW (multipoleL ell) (-Complex.exp X)
noncomputable def horizonCriticalCoefficient (ell : ℕ) (s : ℂ) (R t : ℝ) : ℂ :=
  horizonCriticalPotential ell (horizonCriticalCollarPoint R t)/s^2-
    3/(4*(horizonCriticalScaled s R t)^2)

/-- Instantiation of the frozen local potential theorem for the ACTUAL
left horizon branch. No exterior inverse value or cross-side gluing enters. -/
theorem horizon_critical_collar_rw_local (ell : ℕ) (X : ℂ) (hX : X.re<0)
    (hl : HorizonCriticalLocal X) (s : ℂ) (hs : s ≠ 0) :
    sqrt ‖s‖*‖-s*horizonCriticalOffset X‖*sqrt ‖-s*horizonCriticalOffset X‖*
      ‖horizonCriticalPotential ell X/s^2-3/(4*(-s*horizonCriticalOffset X)^2)‖≤criticalBesselConstant ell := by
  obtain ⟨hr,hw,hrsmall,hwsmall,hi,hlog⟩ := hl
  have hh := critical_rw_scaled_remainder (multipoleL ell) (horizonCriticalRho X)
    (horizonCriticalOffset X) (-s) hr hw (neg_ne_zero.mpr hs) hrsmall hwsmall hi
  simpa only [norm_neg,neg_sq,horizonCriticalPotential,physicalComplexRW,horizonCriticalRho,
    criticalBesselConstant] using hh

/-- Uniform whole-collar weighted bound with an automatically selected R0
independent of ell; the frequency disk supplies norm(s)>=R/2. -/
theorem horizon_critical_collar_rw_weighted (a : ℝ) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → ∀ (ell : ℕ) (s : ℂ) (t : ℝ),
      ‖s+(R:ℂ)‖≤a → |t|≤sqrt R →
      sqrt R*‖horizonCriticalScaled s R t‖*sqrt ‖horizonCriticalScaled s R t‖*
        ‖horizonCriticalCoefficient ell s R t‖≤sqrt 2*criticalBesselConstant ell := by
  obtain ⟨R0,hR0,hb⟩ := horizon_critical_collar_eventually_local a
  refine ⟨R0,hR0,?_⟩
  intro R hR ell s t hDisk ht
  obtain ⟨hp,ha,hlocal⟩ := hb R hR
  have hnorm := critical_collar_frequency_lower ha hDisk
  have hs0 : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : (0:ℝ)<R/2) hnorm)
  have h := horizon_critical_collar_rw_local ell _ (horizon_critical_collar_point_left hp t)
    (hlocal t ht) s hs0
  change sqrt ‖s‖*‖horizonCriticalScaled s R t‖*sqrt ‖horizonCriticalScaled s R t‖*
    ‖horizonCriticalCoefficient ell s R t‖≤criticalBesselConstant ell at h
  have hroot : sqrt R≤sqrt 2*sqrt ‖s‖ := by
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact sqrt_le_sqrt (by linarith)
  have hn : 0≤‖horizonCriticalScaled s R t‖*sqrt ‖horizonCriticalScaled s R t‖*
      ‖horizonCriticalCoefficient ell s R t‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_right hroot hn
  have h2 := mul_le_mul_of_nonneg_left h (sqrt_nonneg 2)
  nlinarith only [h1,h2]

theorem horizon_critical_collar_rw_bound (a : ℝ) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → ∀ (ell : ℕ) (s : ℂ) (t : ℝ),
      ‖s+(R:ℂ)‖≤a → |t|≤sqrt R →
      ‖horizonCriticalCoefficient ell s R t‖≤
        (sqrt 2*criticalBesselConstant ell/sqrt R)/
          (‖horizonCriticalScaled s R t‖*sqrt ‖horizonCriticalScaled s R t‖) := by
  obtain ⟨R0,hR0,hb⟩ := horizon_critical_collar_rw_weighted a
  refine ⟨max R0 (max 1 (2*a)),lt_of_lt_of_le hR0 (le_max_left _ _),?_⟩
  intro R hR ell s t hDisk ht
  have hR0' : R0≤R := (le_max_left _ _).trans hR
  have h1 : 1≤R := (le_max_left 1 (2*a)).trans ((le_max_right _ _).trans hR)
  have hp : 0<R := lt_of_lt_of_le zero_lt_one h1
  have ha : 2*a≤R := (le_max_right 1 (2*a)).trans ((le_max_right _ _).trans hR)
  have hns := critical_collar_frequency_lower ha hDisk
  have hs : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : (0:ℝ)<R/2) hns)
  have hn : 0<‖horizonCriticalScaled s R t‖ := norm_pos_iff.mpr (horizon_critical_collar_scaled_nonzero hs hp.ne' t)
  have hw : 0<‖horizonCriticalScaled s R t‖*sqrt ‖horizonCriticalScaled s R t‖ := mul_pos hn (sqrt_pos.mpr hn)
  apply (le_div_iff₀ hw).mpr
  apply (le_div_iff₀ (sqrt_pos.mpr hp)).mpr
  have h := hb R hR0' ell s t hDisk ht
  convert h using 1 <;> ring

/-- Actual left potential and its comparison error are continuous along the
whole finite real t-line. This is derived from actual horizon analyticity. -/
theorem horizon_critical_collar_potential_continuous (ell : ℕ) {R : ℝ} (hR : 0<R) :
    Continuous (fun t => horizonCriticalPotential ell (horizonCriticalCollarPoint R t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hz := horizon_critical_collar_source_disk _ (horizon_critical_collar_point_left hR t)
  exact (physical_complex_rw_analytic (multipoleL ell) _ (by simpa using hz)).continuousAt.comp
    (((horizon_critical_collar_path_derivative R t).continuousAt.cexp).neg)

theorem horizon_critical_collar_coefficient_continuous (ell : ℕ) {s : ℂ} {R : ℝ}
    (hs : s ≠ 0) (hR : 0<R) : Continuous (horizonCriticalCoefficient ell s R) := by
  unfold horizonCriticalCoefficient
  apply ((horizon_critical_collar_potential_continuous ell hR).div_const (s^2)).sub
  apply continuous_const.div
  · exact continuous_const.mul (by
      have hc : Continuous (horizonCriticalScaled s R) := by
        apply continuous_iff_continuousAt.mpr
        intro t
        exact (horizon_critical_collar_scaled_derivative s R t).continuousAt
      exact hc.pow 2)
  · intro t
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (horizon_critical_collar_scaled_nonzero hs hR.ne' t))

end RWZ
