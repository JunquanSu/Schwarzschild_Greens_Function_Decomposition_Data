import RWZ.CriticalCollarPotentialControls
import RWZ.BesselAffineFramePerturbationDisk

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem critical_collar_bessel_coordinate (s : ℂ) (R t : ℝ) :
    criticalCollarScaled s R t=besselAffineFrameDiskPoint s R t := by
  unfold criticalCollarScaled besselAffineFrameDiskPoint
  ring

noncomputable def criticalCollarBesselRate (ell : ℕ) : ℝ :=
  besselAffineFrameRate (sqrt 2*criticalBesselConstant ell)

noncomputable def criticalCollarBesselErrorConstant (ell : ℕ) : ℝ :=
  2*besselAffineFrameBound*criticalCollarBesselRate ell*Real.exp (criticalCollarBesselRate ell)

theorem critical_collar_bessel_rate_pos (ell : ℕ) : 0<criticalCollarBesselRate ell := by
  have hB : 0<besselAffineFrameBound := lt_of_lt_of_le zero_lt_one bessel_affine_frame_bound_spec.1
  have hC := critical_bessel_constant_pos ell
  unfold criticalCollarBesselRate besselAffineFrameRate
  positivity

theorem critical_collar_bessel_error_constant_pos (ell : ℕ) :
    0<criticalCollarBesselErrorConstant ell := by
  have hB : 0<besselAffineFrameBound := lt_of_lt_of_le zero_lt_one bessel_affine_frame_bound_spec.1
  have hD := critical_collar_bessel_rate_pos ell
  unfold criticalCollarBesselErrorConstant
  positivity

/-- Scalar conversion of the PROVED L1 exponential error to one uniform
inverse-square-root rate. No numerical fitting or tuned cutoff is used. -/
theorem critical_collar_bessel_exponential_rate (ell : ℕ) {R : ℝ} (hR : 1≤R) :
    2*besselAffineFrameBound*
      (Real.exp (besselAffineFrameRate (sqrt 2*criticalBesselConstant ell/sqrt R))-1) ≤
        criticalCollarBesselErrorConstant ell/sqrt R := by
  have hB : 0≤2*besselAffineFrameBound := by
    have h := bessel_affine_frame_bound_spec.1
    positivity
  have hD := (critical_collar_bessel_rate_pos ell).le
  have hs : 1≤sqrt R := by simpa using sqrt_le_sqrt hR
  have hx : criticalCollarBesselRate ell/sqrt R ≤ criticalCollarBesselRate ell :=
    div_le_self hD hs
  rw [bessel_affine_frame_rate_frequency]
  change 2*besselAffineFrameBound*(Real.exp (criticalCollarBesselRate ell/sqrt R)-1) ≤ _
  have he := bessel_frame_perturbation_exp_error_bound (criticalCollarBesselRate ell/sqrt R)
  have hmono := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (div_nonneg hD ((by norm_num : (0:ℝ)≤1).trans hs))
  calc
    _ ≤ 2*besselAffineFrameBound*((criticalCollarBesselRate ell/sqrt R)*
        Real.exp (criticalCollarBesselRate ell/sqrt R)) := mul_le_mul_of_nonneg_left he hB
    _ ≤ 2*besselAffineFrameBound*((criticalCollarBesselRate ell/sqrt R)*
        Real.exp (criticalCollarBesselRate ell)) := mul_le_mul_of_nonneg_left hmono hB
    _ = _ := by unfold criticalCollarBesselErrorConstant; ring

/-- The actual RW potential is supplied internally to the actual ordered
two-column constructor, throughout a whole closed frequency disk/window. -/
theorem critical_collar_bessel_actual_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ (R : ℝ), R0≤R →
      ∀ (s : ℂ), ‖s+(R:ℂ)‖≤a → ∀ t ∈ Icc (-sqrt R) (sqrt R),
        ‖besselAffineFrameDiskPropagator s R (criticalCollarCoefficient ell s R) t-
          besselFramePerturbationFrame (criticalCollarScaled s R t)‖≤C/sqrt R := by
  obtain ⟨Rq,hRq,hq⟩ := critical_collar_actual_coefficient_eventual a
  refine ⟨max Rq (besselAffineFrameDiskCutoff a),criticalCollarBesselErrorConstant ell,
    lt_of_lt_of_le hRq (le_max_left _ _),critical_collar_bessel_error_constant_pos ell,?_⟩
  intro R hR s hs t ht
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans hR
  have hR1 := (bessel_affine_frame_cutoff_scalar ha hRg).1
  have hRp : 0<R := lt_of_lt_of_le zero_lt_one hR1
  have hs0 : s≠0 := by
    intro he
    have hn := (bessel_affine_frame_disk_ratio ha hRg hs).1
    simp only [he,zero_div,norm_zero] at hn
    norm_num at hn
  have hqc : ContinuousOn (criticalCollarCoefficient ell s R) (Icc (-sqrt R) (sqrt R)) :=
    (critical_collar_coefficient_continuous ell hell hRp hs0).continuousOn
  have hqb (u : ℝ) (hu : u∈Icc (-sqrt R) (sqrt R)) :
      ‖criticalCollarCoefficient ell s R u‖≤(sqrt 2*criticalBesselConstant ell/sqrt R)/
        (‖besselAffineFrameDiskPoint s R u‖*sqrt ‖besselAffineFrameDiskPoint s R u‖) := by
    rw [←critical_collar_bessel_coordinate]
    exact hq R ((le_max_left _ _).trans hR) ell s u hs (abs_le.mpr hu)
  have hε : 0≤sqrt 2*criticalBesselConstant ell/sqrt R := by
    have hC := (critical_bessel_constant_pos ell).le
    positivity
  rw [critical_collar_bessel_coordinate]
  exact (bessel_affine_frame_disk_error ha hRg hs hε hqc hqb ht).trans
    (critical_collar_bessel_exponential_rate ell hR1)

end RWZ
