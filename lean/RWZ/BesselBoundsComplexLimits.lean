import RWZ.BesselBoundsComplexRows

/-! Actual two-row complex unit limits, uniformly as the absolute imaginary
height tends to infinity. Both rays and all fixed-width strips are included. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselBoundsUnitHeightError (y : ℝ) : ℝ :=
  ‖besselSecondUnitConstant⁻¹‖ * (12 / y ^ 2 + 3 / y)

theorem bessel_bounds_complex_unit_height_error {z : ℂ} (hz : 0 < |z.im|) :
    ‖Complex.exp z * besselK1UnitRecessiveState z - 1‖ ≤ besselBoundsUnitHeightError |z.im| ∧
      ‖Complex.exp z * deriv besselK1UnitRecessiveState z + 1‖ ≤ besselBoundsUnitHeightError |z.im| := by
  have h := bessel_bounds_complex_unit_rows_error hz
  have hdiv : 3 / ‖z‖ ≤ 3 / |z.im| :=
    div_le_div_of_nonneg_left (by norm_num) hz (Complex.abs_im_le_norm z)
  have hleft : 3 / ‖z‖ ≤ 12 / |z.im| ^ 2 + 3 / |z.im| := by
    have hp : 0 ≤ 12 / |z.im| ^ 2 := by positivity
    linarith
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hleft (norm_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdiv _) (norm_nonneg _))⟩

theorem bessel_bounds_unit_height_error_tendsto :
    Tendsto besselBoundsUnitHeightError atTop (𝓝 0) := by
  have hi : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun y : ℝ => 12 / y ^ 2) atTop (𝓝 0) := by
    simpa [div_pow] using (hi.pow 2).const_mul 12
  have h3 : Tendsto (fun y : ℝ => 3 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun y : ℝ => ‖besselSecondUnitConstant⁻¹‖ * (12 / y ^ 2 + 3 / y)) atTop (𝓝 0)
  simpa only [zero_add, mul_zero] using (h2.add h3).const_mul ‖besselSecondUnitConstant⁻¹‖

/-- No width bound is needed: both actual rows have unit limits along every
path whose absolute imaginary height tends to infinity. -/
theorem bessel_bounds_complex_unit_limits {α : Type*} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto (fun a => |(z a).im|) l atTop) :
    Tendsto (fun a => Complex.exp (z a) * besselK1UnitRecessiveState (z a)) l (𝓝 1) ∧
      Tendsto (fun a => Complex.exp (z a) * deriv besselK1UnitRecessiveState (z a)) l (𝓝 (-1)) := by
  have he := bessel_bounds_unit_height_error_tendsto.comp hz
  have hpos : ∀ᶠ a in l, 0 < |(z a).im| := hz.eventually (eventually_gt_atTop 0)
  have hV : ∀ᶠ a in l, ‖Complex.exp (z a) * besselK1UnitRecessiveState (z a) - 1‖ ≤
      besselBoundsUnitHeightError |(z a).im| := hpos.mono fun _ ha => (bessel_bounds_complex_unit_height_error ha).1
  have hD : ∀ᶠ a in l, ‖Complex.exp (z a) * deriv besselK1UnitRecessiveState (z a) - (-1)‖ ≤
      besselBoundsUnitHeightError |(z a).im| := by
    filter_upwards [hpos] with a ha
    simpa only [sub_neg_eq_add] using (bessel_bounds_complex_unit_height_error ha).2
  constructor
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hV he)
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hD he)

/-- Upper and lower imaginary-ray limits use the same actual normalization. -/
theorem bessel_bounds_complex_unit_ray_limits (upper : Bool) :
    Tendsto (fun y : ℝ => Complex.exp (besselBoundsDirection upper * (y : ℂ)) *
      besselK1UnitRecessiveState (besselBoundsDirection upper * (y : ℂ))) atTop (𝓝 1) ∧
    Tendsto (fun y : ℝ => Complex.exp (besselBoundsDirection upper * (y : ℂ)) *
      deriv besselK1UnitRecessiveState (besselBoundsDirection upper * (y : ℂ))) atTop (𝓝 (-1)) := by
  apply bessel_bounds_complex_unit_limits
  have heq : (fun y : ℝ => |(besselBoundsDirection upper * (y : ℂ)).im|) =ᶠ[atTop] id := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
    have hy' : 0 ≤ y := by simpa only [Set.mem_Ici] using hy
    cases upper <;> simp [besselBoundsDirection, abs_of_nonneg hy']
  exact tendsto_id.congr' heq.symm

/-- Uniform epsilon form on both half-planes, hence every fixed-width strip. -/
theorem bessel_bounds_complex_unit_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ |z.im| →
      ‖Complex.exp z * besselK1UnitRecessiveState z - 1‖ < ε ∧
      ‖Complex.exp z * deriv besselK1UnitRecessiveState z + 1‖ < ε := by
  have hsmall : ∀ᶠ y in atTop, besselBoundsUnitHeightError y < ε :=
    bessel_bounds_unit_height_error_tendsto.eventually (gt_mem_nhds hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hsmall
  refine ⟨max R 1, le_max_right _ _, ?_⟩
  intro z hz
  have hpos : 0 < |z.im| := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_max_right R 1)) hz
  have he := hR |z.im| ((le_max_left R 1).trans hz)
  have h := bessel_bounds_complex_unit_height_error hpos
  exact ⟨h.1.trans_lt he, h.2.trans_lt he⟩

#print axioms bessel_bounds_complex_unit_uniform
#print axioms bessel_bounds_complex_unit_limits
#print axioms bessel_bounds_complex_unit_ray_limits

end RWZ
