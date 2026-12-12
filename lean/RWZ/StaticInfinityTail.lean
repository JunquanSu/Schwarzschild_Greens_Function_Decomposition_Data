import RWZ.StaticHorizonPolar
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000

theorem static_infinity_rho_monotone : Monotone exteriorRho := by
  intro x y hxy
  by_contra! h
  have ht := tortoise_strictMono (exterior_rho_gt_one y) (exterior_rho_gt_one x) h
  rw [exterior_inverse, exterior_inverse] at ht
  linarith

theorem static_infinity_rho_inv_limit (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun x => (exteriorRho x ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn |>.comp exterior_rho_infinity_limit)

theorem static_infinity_majorant_derivative (x : ℝ) :
    HasDerivAt (fun y => -(exteriorRho y ^ 5)⁻¹)
      (5*(exteriorRho x-1)/exteriorRho x^7) x := by
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  convert (((exterior_rho_derivative x).pow 5).inv (pow_ne_zero _ hr)).neg using 1 <;>
    (field_simp; ring)

/-- Integrability is constructed from an explicit monotone primitive, not a
tail-integrability premise. The same majorant serves both physical parities. -/
theorem static_infinity_majorant_integrable (a : ℝ) :
    IntegrableOn (fun x => 5*(exteriorRho x-1)/exteriorRho x^7) (Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => static_infinity_majorant_derivative x)
  · intro x _
    have hr := exterior_rho_gt_one x
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by linarith) _)
  · simpa only [neg_zero] using (static_infinity_rho_inv_limit 5 (by decide)).neg

theorem static_infinity_rho_cube_tail (a : ℝ) :
    IntegrableOn (fun x => (exteriorRho x ^ 6)⁻¹) (Ioi a) := by
  let K := exteriorRho a/(5*(exteriorRho a-1))
  have ha := exterior_rho_gt_one a
  have hcont : Continuous (fun x => (exteriorRho x^6)⁻¹) :=
    (exterior_rho_continuous.pow 6).inv₀ (fun x => pow_ne_zero _ (by have := exterior_rho_gt_one x; linarith))
  apply ((static_infinity_majorant_integrable a).const_mul K).mono'
    hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hr := exterior_rho_gt_one x
  have ham : exteriorRho a ≤ exteriorRho x := static_infinity_rho_monotone hx.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp [K]
  have hr0 : exteriorRho x ≠ 0 := by linarith
  have ha0 : exteriorRho a-1 ≠ 0 := by linarith
  have he : exteriorRho a / (5*(exteriorRho a-1)) *
      (5*(exteriorRho x-1)/exteriorRho x^7) =
      (exteriorRho a*(exteriorRho x-1)/((exteriorRho a-1)*exteriorRho x)) *
        (exteriorRho x^6)⁻¹ := by
    field_simp
    <;> ring
  rw [he]
  apply le_mul_of_one_le_left (by positivity)
  apply (le_div_iff₀ (show 0 < (exteriorRho a-1)*exteriorRho x by
    exact mul_pos (by linarith) (by linarith))).mpr
  nlinarith

/-- The actual improper reduction-of-order tail. -/
noncomputable def staticInfinityTail (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi x, (P y ^ 2)⁻¹

theorem static_infinity_tail_integrable {P : ℝ → ℝ} (hP : Continuous P)
    (hpos : ∀ x, exteriorRho x^3 ≤ P x) (a : ℝ) :
    IntegrableOn (fun x => (P x^2)⁻¹) (Ioi a) := by
  have hp : ∀ x, 0 < P x := fun x => lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hpos x)
  apply (static_infinity_rho_cube_tail a).mono'
    (((hP.pow 2).inv₀ (fun x => pow_ne_zero _ (hp x).ne')).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr : 0 < exteriorRho x := by have := exterior_rho_gt_one x; linarith
  apply inv_anti₀ (pow_pos hr 6)
  have hh := hpos x
  have hr3 : 0 ≤ exteriorRho x^3 := by positivity
  nlinarith [sq_nonneg (P x-exteriorRho x^3)]

theorem static_infinity_inverse_square_continuous {P : ℝ → ℝ} (hP : Continuous P)
    (hp : ∀ x, 0 < P x) : Continuous (fun x => (P x^2)⁻¹) :=
  (hP.pow 2).inv₀ (fun x => pow_ne_zero _ (hp x).ne')

theorem static_infinity_tail_eq {P : ℝ → ℝ} (hc : Continuous P)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (x : ℝ) :
    staticInfinityTail P x = staticInfinityTail P 0 - ∫ y in (0:ℝ)..x, (P y^2)⁻¹ := by
  have hpos : ∀ x, 0 < P x := fun x => lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hp x)
  have hf := static_infinity_inverse_square_continuous hc hpos
  have ha := intervalIntegral_tendsto_integral_Ioi 0 (static_infinity_tail_integrable hc hp 0) tendsto_id
  have hb := (intervalIntegral_tendsto_integral_Ioi x
    (static_infinity_tail_integrable hc hp x) tendsto_id).const_add (∫ y in (0:ℝ)..x, (P y^2)⁻¹)
  have he : (fun b => (∫ y in (0:ℝ)..x, (P y^2)⁻¹) + ∫ y in x..b, (P y^2)⁻¹) =
      (fun b => ∫ y in (0:ℝ)..b, (P y^2)⁻¹) := by
    funext b
    exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x b)
  simp only [id_eq] at ha hb
  rw [he] at hb
  have hh := tendsto_nhds_unique ha hb
  dsimp [staticInfinityTail]
  linarith

theorem static_infinity_tail_derivative {P : ℝ → ℝ} (hc : Continuous P)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (x : ℝ) :
    HasDerivAt (staticInfinityTail P) (-(P x^2)⁻¹) x := by
  have hpos : ∀ x, 0 < P x := fun x => lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hp x)
  have hf := static_infinity_inverse_square_continuous hc hpos
  have hd := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub (staticInfinityTail P 0)
  convert hd using 1
  funext y
  exact static_infinity_tail_eq hc hp y

theorem static_infinity_tail_limit {P : ℝ → ℝ} (hc : Continuous P)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) :
    Tendsto (staticInfinityTail P) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0
    (static_infinity_tail_integrable hc hp 0) tendsto_id).const_sub (staticInfinityTail P 0)
  simp only [id_eq] at h
  have he : staticInfinityTail P = (fun x => staticInfinityTail P 0 - ∫ y in (0:ℝ)..x, (P y^2)⁻¹) :=
    funext (static_infinity_tail_eq hc hp)
  rw [he]
  simpa only [staticInfinityTail, sub_self] using h

end RWZ
