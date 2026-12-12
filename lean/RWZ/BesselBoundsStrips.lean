import RWZ.BesselBoundsRays

/-! Fixed-width strips: finite horizontal propagation from either actual ray.
All constants are independent of the imaginary height. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselBoundsHorizontalDirection (right : Bool) : ℂ :=
  if right then 1 else -1

noncomputable def besselBoundsPoint (upper right : Bool) (s y : ℝ) : ℂ :=
  besselBoundsHorizontalDirection right * (s : ℂ) + besselBoundsDirection upper * (y : ℂ)

theorem bessel_bounds_horizontal_direction_sq (right : Bool) :
    besselBoundsHorizontalDirection right ^ 2 = 1 := by
  cases right <;> norm_num [besselBoundsHorizontalDirection]

theorem bessel_bounds_horizontal_direction_norm (right : Bool) :
    ‖besselBoundsHorizontalDirection right‖ = 1 := by
  cases right <;> simp [besselBoundsHorizontalDirection]

theorem bessel_bounds_point_slit (upper right : Bool) (s : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    besselBoundsPoint upper right s y ∈ Complex.slitPlane := by
  have hn : y ≠ 0 := by linarith
  cases upper <;> cases right <;>
    simp [besselBoundsPoint, besselBoundsDirection, besselBoundsHorizontalDirection,
      Complex.mem_slitPlane_iff, hn]

theorem bessel_bounds_point_norm (upper right : Bool) (s : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ ‖besselBoundsPoint upper right s y‖ := by
  have h := Complex.abs_im_le_norm (besselBoundsPoint upper right s y)
  have habs : |y| = y := abs_of_nonneg (by linarith)
  cases upper <;> cases right <;>
    simp [besselBoundsPoint, besselBoundsDirection, besselBoundsHorizontalDirection, habs] at h ⊢ <;>
    linarith

theorem bessel_bounds_potential_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖1 + 3 / (4 * z ^ 2)‖ ≤ 2 := by
  have hn : 0 < ‖z‖ := by linarith
  calc
    ‖1 + 3 / (4 * z ^ 2)‖ ≤ ‖(1 : ℂ)‖ + ‖3 / (4 * z ^ 2)‖ := norm_add_le _ _
    _ = 1 + 3 / (4 * ‖z‖ ^ 2) := by norm_num [norm_div, norm_mul, norm_pow]
    _ ≤ 2 := by
      have hd : 0 < 4 * ‖z‖ ^ 2 := by positivity
      have hf : 3 / (4 * ‖z‖ ^ 2) ≤ 1 := (div_le_one hd).2 (by nlinarith)
      linarith

noncomputable def besselBoundsHorizontalValue (second upper right : Bool) (y s : ℝ) : ℂ :=
  besselBoundsState second (besselBoundsPoint upper right s y)

noncomputable def besselBoundsHorizontalFirst (second upper right : Bool) (y s : ℝ) : ℂ :=
  besselBoundsFirst second (besselBoundsPoint upper right s y) * besselBoundsHorizontalDirection right

theorem bessel_bounds_horizontal_value_hasDerivAt (second upper right : Bool)
    {y : ℝ} (hy : 1 ≤ y) (s : ℝ) :
    HasDerivAt (besselBoundsHorizontalValue second upper right y)
      (besselBoundsHorizontalFirst second upper right y s) s := by
  simpa only [besselBoundsHorizontalValue, besselBoundsHorizontalFirst, besselBoundsPoint,
    mul_one, Function.comp_apply, id_eq] using
    ((bessel_bounds_state_hasDerivAt second (bessel_bounds_point_slit upper right s hy)).comp
    (s : ℂ) (((hasDerivAt_id (s : ℂ)).const_mul (besselBoundsHorizontalDirection right)).add_const
      (besselBoundsDirection upper * (y : ℂ)))).comp_ofReal

theorem bessel_bounds_horizontal_first_hasDerivAt (second upper right : Bool)
    {y : ℝ} (hy : 1 ≤ y) (s : ℝ) :
    HasDerivAt (besselBoundsHorizontalFirst second upper right y)
      ((1 + 3 / (4 * besselBoundsPoint upper right s y ^ 2)) *
        besselBoundsHorizontalValue second upper right y s) s := by
  have h := (((bessel_bounds_first_hasDerivAt second (bessel_bounds_point_slit upper right s hy)).comp
    (s : ℂ) (((hasDerivAt_id (s : ℂ)).const_mul (besselBoundsHorizontalDirection right)).add_const
      (besselBoundsDirection upper * (y : ℂ)))).comp_ofReal).mul_const
        (besselBoundsHorizontalDirection right)
  convert h using 1
  dsimp only [besselBoundsHorizontalValue]
  have hd := bessel_bounds_horizontal_direction_sq right
  calc
    (1 + 3 / (4 * besselBoundsPoint upper right s y ^ 2)) *
        besselBoundsState second (besselBoundsPoint upper right s y) =
      ((1 + 3 / (4 * besselBoundsPoint upper right s y ^ 2)) *
        besselBoundsState second (besselBoundsPoint upper right s y)) *
          besselBoundsHorizontalDirection right ^ 2 := by rw [hd, mul_one]
    _ = _ := by ring

theorem bessel_bounds_horizontal_first_norm (second upper right : Bool) (y s : ℝ) :
    ‖besselBoundsHorizontalFirst second upper right y s‖ =
      ‖besselBoundsFirst second (besselBoundsPoint upper right s y)‖ := by
  simp [besselBoundsHorizontalFirst, norm_mul, bessel_bounds_horizontal_direction_norm]

theorem bessel_bounds_actual_horizontal_energy (second upper right : Bool)
    {y s : ℝ} (hy : 1 ≤ y) (hs : 0 ≤ s) :
    besselBoundsEnergy (besselBoundsState second (besselBoundsPoint upper right s y))
      (besselBoundsFirst second (besselBoundsPoint upper right s y)) ≤
        Real.exp (3 * s) * (Real.exp (3 / 4) * besselBoundsAnchor second upper) := by
  have h := bessel_bounds_horizontal_energy_comparison hs
    (fun t _ => bessel_bounds_horizontal_value_hasDerivAt second upper right hy t)
    (fun t _ => bessel_bounds_horizontal_first_hasDerivAt second upper right hy t)
    (fun t _ => bessel_bounds_potential_norm (bessel_bounds_point_norm upper right t hy))
  have he : besselBoundsEnergy (besselBoundsState second (besselBoundsPoint upper right s y))
      (besselBoundsFirst second (besselBoundsPoint upper right s y)) ≤
        Real.exp (3 * s) * besselBoundsEnergy
          (besselBoundsState second (besselBoundsDirection upper * (y : ℂ)))
          (besselBoundsFirst second (besselBoundsDirection upper * (y : ℂ))) := by
    simpa [besselBoundsEnergy, besselBoundsHorizontalValue, bessel_bounds_horizontal_first_norm,
      besselBoundsPoint] using h
  exact he.trans (mul_le_mul_of_nonneg_left (bessel_bounds_actual_ray_energy second upper hy)
    (le_of_lt (Real.exp_pos _)))

/-- A height-independent constant made only from the actual ±i state anchors. -/
noncomputable def besselBoundsStripEnergyConstant (second : Bool) (A : ℝ) : ℝ :=
  Real.exp (3 * A) * (Real.exp (3 / 4) *
    (besselBoundsAnchor second true + besselBoundsAnchor second false))

theorem bessel_bounds_strip_energy_constant_nonneg (second : Bool) (A : ℝ) :
    0 ≤ besselBoundsStripEnergyConstant second A := by
  unfold besselBoundsStripEnergyConstant
  exact mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt (Real.exp_pos _))
    (add_nonneg (bessel_bounds_anchor_nonneg _ _) (bessel_bounds_anchor_nonneg _ _)))

theorem bessel_bounds_parametrized_strip_energy (second upper right : Bool)
    {A y s : ℝ} (hy : 1 ≤ y) (hs : 0 ≤ s) (hsA : s ≤ A) :
    besselBoundsEnergy (besselBoundsState second (besselBoundsPoint upper right s y))
      (besselBoundsFirst second (besselBoundsPoint upper right s y)) ≤
        besselBoundsStripEnergyConstant second A := by
  have hanchor : besselBoundsAnchor second upper ≤
      besselBoundsAnchor second true + besselBoundsAnchor second false := by
    cases upper
    · exact le_add_of_nonneg_left (bessel_bounds_anchor_nonneg second true)
    · exact le_add_of_nonneg_right (bessel_bounds_anchor_nonneg second false)
  exact (bessel_bounds_actual_horizontal_energy second upper right hy hs).trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (mul_le_mul_of_nonneg_left hanchor (le_of_lt (Real.exp_pos _)))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (bessel_bounds_anchor_nonneg _ _))
      (le_of_lt (Real.exp_pos _)))

/-- Every point is represented by one of the four horizontal half-paths. -/
theorem bessel_bounds_point_representation (z : ℂ) :
    ∃ upper right, besselBoundsPoint upper right |z.re| |z.im| = z := by
  rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
  · refine ⟨true, true, ?_⟩
    apply Complex.ext <;> simp [besselBoundsPoint, besselBoundsDirection,
      besselBoundsHorizontalDirection, abs_of_nonneg hr, abs_of_nonneg hi]
  · refine ⟨false, true, ?_⟩
    apply Complex.ext <;> simp [besselBoundsPoint, besselBoundsDirection,
      besselBoundsHorizontalDirection, abs_of_nonneg hr, abs_of_nonpos hi]
  · refine ⟨true, false, ?_⟩
    apply Complex.ext <;> simp [besselBoundsPoint, besselBoundsDirection,
      besselBoundsHorizontalDirection, abs_of_nonpos hr, abs_of_nonneg hi]
  · refine ⟨false, false, ?_⟩
    apply Complex.ext <;> simp [besselBoundsPoint, besselBoundsDirection,
      besselBoundsHorizontalDirection, abs_of_nonpos hr, abs_of_nonpos hi]

theorem bessel_bounds_strip_slit {z : ℂ} (hz : 1 ≤ |z.im|) : z ∈ Complex.slitPlane := by
  apply Or.inr
  intro hzero
  rw [hzero, abs_zero] at hz
  linarith

/-- Actual two-row energy on both full fixed-width strips. -/
theorem bessel_bounds_actual_strip_energy (second : Bool) {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖besselBoundsState second z‖ ^ 2 + ‖deriv (besselBoundsState second) z‖ ^ 2 ≤
      besselBoundsStripEnergyConstant second A := by
  obtain ⟨upper, right, heq⟩ := bessel_bounds_point_representation z
  have h := bessel_bounds_parametrized_strip_energy second upper right hy (abs_nonneg z.re) hx
  rw [heq] at h
  rw [bessel_bounds_state_deriv second (bessel_bounds_strip_slit hy)]
  exact h

noncomputable def besselBoundsStripConstant (second : Bool) (A : ℝ) : ℝ :=
  Real.sqrt (besselBoundsStripEnergyConstant second A)

/-- Bounds for the actual value and actual z derivative, not formal state rows. -/
theorem bessel_bounds_actual_strip_rows (second : Bool) {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖besselBoundsState second z‖ ≤ besselBoundsStripConstant second A ∧
      ‖deriv (besselBoundsState second) z‖ ≤ besselBoundsStripConstant second A := by
  have h := bessel_bounds_actual_strip_energy second hy hx
  have hc := bessel_bounds_strip_energy_constant_nonneg second A
  have hs := Real.sq_sqrt hc
  have hp := Real.sqrt_nonneg (besselBoundsStripEnergyConstant second A)
  dsimp [besselBoundsStripConstant]
  constructor <;> nlinarith [sq_nonneg ‖besselBoundsState second z‖,
    sq_nonneg ‖deriv (besselBoundsState second) z‖]

/-- Named actual canonical columns, ready for physical matching consumers. -/
theorem bessel_bounds_canonical_basis_strip {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    (‖besselSecondRegularState z‖ ≤ besselBoundsStripConstant false A ∧
      ‖deriv besselSecondRegularState z‖ ≤ besselBoundsStripConstant false A) ∧
    (‖besselK1CanonicalState z‖ ≤ besselBoundsStripConstant true A ∧
      ‖deriv besselK1CanonicalState z‖ ≤ besselBoundsStripConstant true A) := by
  exact ⟨bessel_bounds_actual_strip_rows false hy hx, bessel_bounds_actual_strip_rows true hy hx⟩

end RWZ
