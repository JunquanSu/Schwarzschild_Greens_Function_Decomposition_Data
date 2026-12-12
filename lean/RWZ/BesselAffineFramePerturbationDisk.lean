import RWZ.BesselAffineFramePerturbationMass
import RWZ.BesselAffineFramePerturbationEndpoints

/-! Production facade: actual fixed-physical-path affine Bessel comparison
on the WHOLE closed frequency disk, in both actual rows/columns. Physical q,
entry germ and horizon identification remain separate proved consumers. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselAffineFrameDiskCoordinates (s : ℂ) (R : ℝ) (q : ℝ → ℂ) :=
  besselAffineFrameCoordinates (s / (R : ℂ)) (besselAffineFrameDiskTangent s R) (-Real.sqrt R) (Real.sqrt R) q

noncomputable def besselAffineFrameDiskPropagator (s : ℂ) (R : ℝ) (q : ℝ → ℂ) :=
  besselAffineFramePropagator (s / (R : ℂ)) (besselAffineFrameDiskTangent s R) (-Real.sqrt R) (Real.sqrt R) q

theorem bessel_affine_frame_disk_path_strip {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    ∀ t ∈ Icc (-Real.sqrt R) (Real.sqrt R),
      BesselAffineFrameStrip (besselAffineFramePoint (s / (R : ℂ)) (besselAffineFrameDiskTangent s R) t) := by
  intro t ht
  rw [← bessel_affine_frame_disk_point_affine]
  exact bessel_affine_frame_disk_strip hA hR hs (abs_le.mpr ht)

theorem bessel_affine_frame_disk_path_clearance {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    ∀ t ∈ Icc (-Real.sqrt R) (Real.sqrt R), ‖besselFramePerturbationPoint 1 t‖ / 2 ≤
      ‖besselAffineFramePoint (s / (R : ℂ)) (besselAffineFrameDiskTangent s R) t‖ := by
  intro t _
  rw [← bessel_affine_frame_disk_point_affine]
  exact bessel_affine_frame_disk_clearance hA hR hs t

theorem bessel_affine_frame_disk_actual_ode {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc (-Real.sqrt R) (Real.sqrt R)))
    (v : BesselFramePerturbationState) {t : ℝ} (ht : t ∈ Icc (-Real.sqrt R) (Real.sqrt R)) :
    HasDerivAt (fun u => besselAffineFrameDiskPropagator s R q u v)
      (besselAffineFrameDiskTangent s R * (besselAffineFrameDiskPropagator s R q t v).2,
       besselAffineFrameDiskTangent s R * (1 + 3 / (4 * besselAffineFrameDiskPoint s R t ^ 2) + q t) *
         (besselAffineFrameDiskPropagator s R q t v).1) t := by
  have hh := bessel_affine_frame_actual_two_row_ode (s / (R : ℂ)) (besselAffineFrameDiskTangent s R)
    (show -Real.sqrt R ≤ Real.sqrt R by linarith [Real.sqrt_nonneg R])
    (bessel_affine_frame_disk_path_strip hA hR hs) hq v ht
  simpa only [← bessel_affine_frame_disk_point_affine] using hh

theorem bessel_affine_frame_disk_initial (s : ℂ) (R : ℝ) (q : ℝ → ℂ) :
    besselAffineFrameDiskPropagator s R q (-Real.sqrt R) =
      besselFramePerturbationFrame (besselAffineFrameDiskPoint s R (-Real.sqrt R)) := by
  rw [bessel_affine_frame_disk_point_affine]
  exact bessel_affine_frame_propagator_initial _ _ _ _ _

theorem bessel_affine_frame_disk_relative_error {A R ε : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc (-Real.sqrt R) (Real.sqrt R)))
    (hqb : ∀ t ∈ Icc (-Real.sqrt R) (Real.sqrt R), ‖q t‖ ≤ ε /
      (‖besselAffineFrameDiskPoint s R t‖ * Real.sqrt ‖besselAffineFrameDiskPoint s R t‖))
    {t : ℝ} (ht : t ∈ Icc (-Real.sqrt R) (Real.sqrt R)) :
    ‖besselAffineFrameDiskCoordinates s R q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState‖ ≤
      Real.exp (besselAffineFrameRate ε) - 1 :=
  bessel_affine_frame_uniform_relative_error _ _
    (show -Real.sqrt R ≤ Real.sqrt R by linarith [Real.sqrt_nonneg R]) hε
    (bessel_affine_frame_disk_tangent_bound hA hR hs) (bessel_affine_frame_disk_path_strip hA hR hs)
    (bessel_affine_frame_disk_path_clearance hA hR hs) hq
    (fun u hu => by simpa only [← bessel_affine_frame_disk_point_affine] using hqb u hu) ht

theorem bessel_affine_frame_disk_error {A R ε : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc (-Real.sqrt R) (Real.sqrt R)))
    (hqb : ∀ t ∈ Icc (-Real.sqrt R) (Real.sqrt R), ‖q t‖ ≤ ε /
      (‖besselAffineFrameDiskPoint s R t‖ * Real.sqrt ‖besselAffineFrameDiskPoint s R t‖))
    {t : ℝ} (ht : t ∈ Icc (-Real.sqrt R) (Real.sqrt R)) :
    ‖besselAffineFrameDiskPropagator s R q t - besselFramePerturbationFrame (besselAffineFrameDiskPoint s R t)‖ ≤
      2 * besselAffineFrameBound * (Real.exp (besselAffineFrameRate ε) - 1) := by
  have hh := bessel_affine_frame_uniform_error (s / (R : ℂ)) (besselAffineFrameDiskTangent s R)
    (show -Real.sqrt R ≤ Real.sqrt R by linarith [Real.sqrt_nonneg R]) hε
    (bessel_affine_frame_disk_tangent_bound hA hR hs) (bessel_affine_frame_disk_path_strip hA hR hs)
    (bessel_affine_frame_disk_path_clearance hA hR hs) hq
    (fun u hu => by simpa only [← bessel_affine_frame_disk_point_affine] using hqb u hu) ht
  simpa only [← bessel_affine_frame_disk_point_affine] using hh

theorem bessel_affine_frame_disk_both_columns {A R ε : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc (-Real.sqrt R) (Real.sqrt R)))
    (hqb : ∀ t ∈ Icc (-Real.sqrt R) (Real.sqrt R), ‖q t‖ ≤ ε /
      (‖besselAffineFrameDiskPoint s R t‖ * Real.sqrt ‖besselAffineFrameDiskPoint s R t‖))
    {t : ℝ} (ht : t ∈ Icc (-Real.sqrt R) (Real.sqrt R)) (first recessive : Bool) :
    ‖besselFramePerturbationStateRow first
      (besselAffineFrameDiskPropagator s R q t (besselFramePerturbationUnit recessive)) -
        besselFramePerturbationRow first recessive (besselAffineFrameDiskPoint s R t)‖ ≤
      2 * besselAffineFrameBound * (Real.exp (besselAffineFrameRate ε) - 1) := by
  have hb := bessel_affine_frame_disk_error hA hR hs hε hq hqb ht
  have hunit : ‖besselFramePerturbationUnit recessive‖ = 1 := by
    cases recessive <;> norm_num [besselFramePerturbationUnit, Prod.norm_def]
  have hvec := ((besselAffineFrameDiskPropagator s R q t - besselFramePerturbationFrame (besselAffineFrameDiskPoint s R t)).le_opNorm
    (besselFramePerturbationUnit recessive)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [hunit,mul_one] at hvec
  have hrow : ‖besselFramePerturbationStateRow first
      ((besselAffineFrameDiskPropagator s R q t - besselFramePerturbationFrame (besselAffineFrameDiskPoint s R t))
        (besselFramePerturbationUnit recessive))‖ ≤
    ‖(besselAffineFrameDiskPropagator s R q t - besselFramePerturbationFrame (besselAffineFrameDiskPoint s R t))
        (besselFramePerturbationUnit recessive)‖ := by
    cases first
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hh := hrow.trans hvec
  cases first <;> cases recessive <;> simpa [besselFramePerturbationStateRow, besselFramePerturbationUnit,
    bessel_frame_perturbation_frame_apply,besselFramePerturbationRow] using hh

theorem bessel_affine_frame_rate_frequency (C R : ℝ) :
    besselAffineFrameRate (C / Real.sqrt R) = besselAffineFrameRate C / Real.sqrt R := by
  unfold besselAffineFrameRate
  ring

end RWZ
