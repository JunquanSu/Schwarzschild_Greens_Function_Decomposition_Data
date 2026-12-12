import RWZ.BesselMatchRay
import RWZ.BesselMatchIntegrableWeight

/-! Actual Bochner-integrable comparison action, with explicit O(epsilon)
bounds in both regular state weights. The only q bound is the consumer's
pointwise forcing estimate; the Bessel kernel bound is already proved. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

theorem bessel_match_ray_column_continuousOn (b upper : Bool) :
    ContinuousOn (besselMatchRayColumn b upper) (Ioi (0 : ℝ)) := by
  intro t ht
  exact (bessel_match_ray_column_hasDerivAt b upper ht).continuousAt.continuousWithinAt

theorem bessel_match_path_row_continuousOn (first upper : Bool) (s : ℝ) :
    ContinuousOn (besselMatchPathRow first upper s) (Ioi (0 : ℝ)) := by
  have hP := bessel_match_ray_column_continuousOn false upper
  have hU := bessel_match_ray_column_continuousOn true upper
  cases first
  · exact (((continuousOn_const.mul hU).sub (continuousOn_const.mul hP)).div_const 2).div_const _
  · exact ((continuousOn_const.mul hU).sub (continuousOn_const.mul hP)).div_const 2

noncomputable def besselMatchActionRow (first upper : Bool) (q f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ in Ioc 0 s, besselMatchPathRow first upper s t * q t * f t

theorem bessel_match_majorant_partial_integral {s : ℝ} :
    (∫ t : ℝ in Ioc 0 s, besselMatchMajorant t) ≤ 4 := by
  rw [← bessel_match_majorant_integral]
  apply setIntegral_mono_set bessel_match_majorant_integrable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (bessel_match_majorant_pos ht).le
  · exact Eventually.of_forall (fun _ ht => ht.1)

/-- Actual endpoint-integrable Volterra action and its two-row weighted error. -/
theorem bessel_match_actual_action_integrable_bound (first upper : Bool) {s ε Y : ℝ}
    (hs : 0 < s) (hε : 0 ≤ ε) (hY : 0 ≤ Y) (q f : ℝ → ℂ)
    (hqmeas : AEStronglyMeasurable q (volume.restrict (Ioc 0 s)))
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 s)))
    (hq : ∀ t ∈ Ioc 0 s, ‖q t‖ ≤ ε / (t * Real.sqrt t))
    (hf : ∀ t ∈ Ioc 0 s, ‖f t‖ ≤ Y * besselMatchWeight false t) :
    IntegrableOn (fun t => besselMatchPathRow first upper s t * q t * f t) (Ioc 0 s) ∧
      ‖besselMatchActionRow first upper q f s‖ ≤
        4 * ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s := by
  let K : ℝ := ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s
  have hK : 0 ≤ K := by dsimp [K]; exact mul_nonneg (by positivity) (bessel_match_weight_pos first hs).le
  have hmajor : IntegrableOn (fun t => K * besselMatchMajorant t) (Ioc 0 s) :=
    (bessel_match_majorant_integrable.mono_set (fun _ h => h.1)).const_mul K
  have hpoint (t : ℝ) (ht : t ∈ Ioc 0 s) :
      ‖besselMatchPathRow first upper s t * q t * f t‖ ≤ K * besselMatchMajorant t := by
    rw [norm_mul, norm_mul, bessel_match_path_row_norm]
    have h := bessel_match_actual_perturbation_integrand first upper ht.1 ht.2 hε hY (hq t ht) (hf t ht)
    simpa only [norm_mul] using h
  have hmeas : AEStronglyMeasurable (fun t => besselMatchPathRow first upper s t * q t * f t)
      (volume.restrict (Ioc 0 s)) :=
    (((bessel_match_path_row_continuousOn first upper s).mono (fun _ ht => ht.1)).aestronglyMeasurable
      measurableSet_Ioc).mul hqmeas |>.mul hfmeas
  have hint : IntegrableOn (fun t => besselMatchPathRow first upper s t * q t * f t) (Ioc 0 s) :=
    hmajor.mono' hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hpoint t ht)
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 s, ‖besselMatchPathRow first upper s t * q t * f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioc 0 s, K * besselMatchMajorant t := by
      apply integral_mono_ae hint.norm hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hpoint t ht
    _ = K * ∫ t : ℝ in Ioc 0 s, besselMatchMajorant t := integral_const_mul _ _
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left bessel_match_majorant_partial_integral hK
    _ = _ := by dsimp [K]; ring

/-- The consumer's physical nu scale is substituted only after the kernel proof. -/
theorem bessel_match_actual_nu_action_bound (first upper : Bool) {s C Y : ℝ} {ν : ℂ}
    (hs : 0 < s) (hC : 0 ≤ C) (hY : 0 ≤ Y) (q f : ℝ → ℂ)
    (hqmeas : AEStronglyMeasurable q (volume.restrict (Ioc 0 s)))
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 s)))
    (hq : ∀ t ∈ Ioc 0 s, ‖q t‖ ≤ (C / Real.sqrt ‖ν‖) / (t * Real.sqrt t))
    (hf : ∀ t ∈ Ioc 0 s, ‖f t‖ ≤ Y * besselMatchWeight false t) :
    ‖besselMatchActionRow first upper q f s‖ ≤
      4 * (C / Real.sqrt ‖ν‖) * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s :=
  (bessel_match_actual_action_integrable_bound first upper hs (div_nonneg hC (Real.sqrt_nonneg _)) hY
    q f hqmeas hfmeas hq hf).2

end RWZ
