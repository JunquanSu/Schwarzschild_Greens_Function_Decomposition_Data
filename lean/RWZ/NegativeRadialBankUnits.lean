import RWZ.NegativeRadialBankPullback

namespace RWZ.NegativeRadialBank
open Set Filter Complex
open scoped Topology

theorem negative_curve_unit_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {α : Type*} {l : Filter α} {r : α→ℂ} (hr : Tendsto (fun a=>(r a).re) l atBot) :
    Tendsto (fun a=>NegativeRadialContinuation.value L N (r a)/
      Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (r a))) l (𝓝 1) ∧
    Tendsto (fun a=>NegativeRadialContinuation.first L N (r a)/
      (((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (r a)))) l (𝓝 1) := by
  have hR := tendsto_neg_atBot_atTop.comp hr
  have hb1 : Tendsto (fun x : ℝ=>8*(L+3)/((N:ℝ)*x)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0)).const_mul (8*(L+3)/(N:ℝ))
    convert h using 1
    · ext x;ring
    · ring
  have hb2 : Tendsto (fun x : ℝ=>256*(L+3)/((N:ℝ)^2*x^2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0)).pow 2).const_mul
      (256*(L+3)/(N:ℝ)^2)
    convert h using 1
    · ext x;ring
    · ring
  have hb := (hb1.add hb2).comp hR
  have he := hr.eventually (eventually_lt_atBot (-4*NegativeRadialJost.cutoff L N))
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun a=>norm_nonneg _)) _ (hb1.comp hR)
    filter_upwards [he] with a ha
    exact (NegativeRadialContinuation.actual_unit_rows_error hL hN ha).1
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun a=>norm_nonneg _)) _ (by simpa only [zero_add] using hb)
    filter_upwards [he] with a ha
    exact (NegativeRadialContinuation.actual_unit_rows_error hL hN ha).2

theorem actual_ray_pullback_unit_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ=>pullbackValue L N σ (exteriorRayPoint A 0 σ t)/
      Complex.exp (((N:ℂ)/2)*exteriorRayPoint A 0 σ t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ=>pullbackFirst L N σ (exteriorRayPoint A 0 σ t)/
      Complex.exp (((N:ℂ)/2)*exteriorRayPoint A 0 σ t)) atTop (𝓝 ((N:ℂ)/2)) := by
  have hu := negative_curve_unit_rows hL hN (actual_ray_rho_re_atBot hA hσ)
  constructor
  · apply hu.1.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (actual_normalization_dictionary N hA hσ ht _).symm
  · have h := hu.2.const_mul ((N:ℂ)/2)
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [pullbackFirst,actual_normalization_dictionary N hA hσ ht]
    have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    change ((N:ℂ)/2)*(NegativeRadialContinuation.first L N (rayRho A σ t)/
      (((N:ℂ)/2)*Complex.exp (((N:ℂ)/2)*NegativeRadialJost.phase (rayRho A σ t))))=_
    unfold rayRho
    field_simp
    ring

end RWZ.NegativeRadialBank
