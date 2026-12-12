import RWZ.HorizonCriticalCollarState
import RWZ.BesselAffineFramePerturbationDisk

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Actual LEFT physical q supplied internally to the SAME affine Bessel
constructor. This is a finite local operator comparison; it neither chooses
an asymptotic physical entry row nor claims an incidence/matching theorem. -/
theorem horizon_critical_collar_affine_error {a : ℝ} (ha : 0≤a) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → ∀ (ell : ℕ) (s : ℂ), ‖s+(R:ℂ)‖≤a →
      ∀ t ∈ Icc (-sqrt R) (sqrt R),
      ‖besselAffineFrameDiskPropagator s R (horizonCriticalCoefficient ell s R) t-
        besselFramePerturbationFrame (horizonCriticalScaled s R t)‖≤
        2*besselAffineFrameBound*(Real.exp
          (besselAffineFrameRate (sqrt 2*criticalBesselConstant ell/sqrt R))-1) := by
  obtain ⟨Rq,hRq,hq⟩ := horizon_critical_collar_rw_bound a
  refine ⟨max Rq (besselAffineFrameDiskCutoff a),lt_of_lt_of_le hRq (le_max_left _ _),?_⟩
  intro R hR ell s hs t ht
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans hR
  have hR1 := (bessel_affine_frame_cutoff_scalar ha hRg).1
  have hRp : 0<R := lt_of_lt_of_le zero_lt_one hR1
  have hs0 : s ≠ 0 := by
    intro he
    have hh := (bessel_affine_frame_disk_ratio ha hRg hs).1
    simp only [he,zero_div,norm_zero] at hh
    norm_num at hh
  have hqc : ContinuousOn (horizonCriticalCoefficient ell s R) (Icc (-sqrt R) (sqrt R)) :=
    (horizon_critical_collar_coefficient_continuous ell hs0 hRp).continuousOn
  have hqb (u : ℝ) (hu : u∈Icc (-sqrt R) (sqrt R)) :
      ‖horizonCriticalCoefficient ell s R u‖≤(sqrt 2*criticalBesselConstant ell/sqrt R)/
        (‖besselAffineFrameDiskPoint s R u‖*sqrt ‖besselAffineFrameDiskPoint s R u‖) := by
    rw [←horizon_critical_collar_affine]
    exact hq R ((le_max_left _ _).trans hR) ell s u hs (abs_le.mpr hu)
  have hε : 0≤sqrt 2*criticalBesselConstant ell/sqrt R := by
    have hC := (critical_bessel_constant_pos ell).le
    positivity
  rw [horizon_critical_collar_affine]
  exact bessel_affine_frame_disk_error ha hRg hs hε hqc hqb ht

theorem horizon_critical_collar_affine_strip {a R t : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (ht : |t|≤sqrt R) : BesselAffineFrameStrip (horizonCriticalScaled s R t) := by
  rw [horizon_critical_collar_affine]
  exact bessel_affine_frame_disk_strip ha hR hs ht

end RWZ
