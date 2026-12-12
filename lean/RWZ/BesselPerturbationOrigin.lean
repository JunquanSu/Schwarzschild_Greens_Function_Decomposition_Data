import RWZ.BesselPerturbationState

/-! Exact regular endpoint normalization of the actual constructed column.
The leading phase is derived from the principal square root on d=+-i,
not fitted. Both value and actual derivative regular units are proved. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselPerturbationLeading (upper : Bool) : ℂ :=
  besselSecondUnitConstant * besselBoundsDirection upper * besselSecondSqrt (besselBoundsDirection upper)

noncomputable def besselPerturbationOriginWeight (first : Bool) (s : ℝ) : ℝ :=
  if first then Real.sqrt s else s * Real.sqrt s

theorem bessel_perturbation_sqrt_ray (upper : Bool) {s : ℝ} (hs : 0 < s) :
    besselSecondSqrt (besselBoundsDirection upper * (s : ℂ)) =
      besselSecondSqrt (besselBoundsDirection upper) * (Real.sqrt s : ℂ) := by
  have heq : Complex.log (besselBoundsDirection upper * (s : ℂ)) =
      Complex.log (besselBoundsDirection upper) + Complex.log (s : ℂ) := by
    rw [Complex.log_mul_ofReal s hs _ (bessel_match_direction_ne_zero upper), ← Complex.ofReal_log hs.le]
    ring
  calc
    _ = besselSecondSqrt (besselBoundsDirection upper) * besselSecondSqrt (s : ℂ) := by
      unfold besselSecondSqrt
      rw [heq, add_div, Complex.exp_add]
    _ = _ := by rw [bessel_second_sqrt_ofReal hs]

theorem bessel_perturbation_leading_ne_zero (upper : Bool) : besselPerturbationLeading upper ≠ 0 := by
  have hd := bessel_match_direction_ne_zero upper
  have hz : besselBoundsDirection upper ∈ Complex.slitPlane := by
    simpa using bessel_match_ray_slit upper (by norm_num : (0 : ℝ) < 1)
  have hs : besselSecondSqrt (besselBoundsDirection upper) ≠ 0 := by
    intro h
    have hh := bessel_second_sqrt_sq hz
    rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
    exact hd hh.symm
  exact mul_ne_zero (mul_ne_zero bessel_second_unit_constant_ne_zero hd) hs

theorem bessel_perturbation_seed_value_formula (upper : Bool) {s : ℝ} (hs : 0 < s) :
    besselMatchRayColumn false upper s = besselPerturbationLeading upper * ((s * Real.sqrt s : ℝ) : ℂ) *
      besselRegularAux 0 ((besselBoundsDirection upper * (s : ℂ)) ^ 2 / 4) := by
  unfold besselMatchRayColumn besselMatchColumn besselSecondScaledRegularState besselSecondRegularState
  simp only [Bool.false_eq_true, if_false]
  rw [bessel_I1_eq_aux, bessel_perturbation_sqrt_ray upper hs]
  unfold besselPerturbationLeading
  push_cast
  ring

theorem bessel_perturbation_seed_first_formula (upper : Bool) {s : ℝ} (hs : 0 < s) :
    besselMatchRayFirst false upper s = besselPerturbationLeading upper * (Real.sqrt s : ℂ) *
      ((3 / 2 : ℂ) * besselRegularAux 0 ((besselBoundsDirection upper * (s : ℂ)) ^ 2 / 4) +
        (besselBoundsDirection upper * (s : ℂ)) ^ 2 / 2 *
          besselRegularAux 1 ((besselBoundsDirection upper * (s : ℂ)) ^ 2 / 4)) := by
  unfold besselMatchRayFirst
  rw [bessel_match_column_deriv false (bessel_match_ray_slit upper hs)]
  simp only [besselMatchScale, Bool.false_eq_true, if_false, besselBoundsFirst, besselBoundsRaw]
  rw [bessel_I1_eq_aux, bessel_I1_deriv, besselI1First, bessel_perturbation_sqrt_ray upper hs]
  unfold besselPerturbationLeading
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  ring_nf
  field_simp [bessel_match_direction_ne_zero upper, hn]
  ring

/-- Actual seed units (1,3/2) with the exact principal branch phase. -/
theorem bessel_perturbation_seed_origin_units (first upper : Bool) :
    Tendsto (fun s : ℝ => besselPerturbationTermRow first upper (fun _ => 0) 0 s /
      (besselPerturbationLeading upper * (besselPerturbationOriginWeight first s : ℂ))) (𝓝[>] 0)
        (𝓝 (if first then (3 / 2 : ℂ) else 1)) := by
  let w : ℝ → ℂ := fun s => (besselBoundsDirection upper * (s : ℂ)) ^ 2 / 4
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hA (j : ℕ) : Continuous (fun s => besselRegularAux j (w s)) :=
    (continuous_iff_continuousAt.mpr (fun z => (bessel_aux_analytic j z).continuousAt)).comp hw
  have hPoly : Continuous (fun s : ℝ => (besselBoundsDirection upper * (s : ℂ)) ^ 2 / 2) := by fun_prop
  have hExpr : Continuous (fun s => (3 / 2 : ℂ) * besselRegularAux 0 (w s) +
      (besselBoundsDirection upper * (s : ℂ)) ^ 2 / 2 * besselRegularAux 1 (w s)) := by
    exact (continuous_const.mul (hA 0)).add (hPoly.mul (hA 1))
  cases first
  · have hlim := ((hA 0).tendsto (0 : ℝ)).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have ht : besselRegularAux 0 (w 0) = 1 := by norm_num [w, bessel_aux_zero, besselRegularAuxCoeff]
    rw [ht] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    simp only [besselPerturbationTermRow, besselPerturbationOriginWeight, Bool.false_eq_true, if_false]
    rw [bessel_perturbation_seed_value_formula upper hs']
    dsimp only [w]
    field_simp [bessel_perturbation_leading_ne_zero upper, hs'.ne', (Real.sqrt_pos.2 hs').ne']
  · have hlim := (hExpr.tendsto (0 : ℝ)).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have ht : (3 / 2 : ℂ) * besselRegularAux 0 (w 0) +
        (besselBoundsDirection upper * ((0 : ℝ) : ℂ)) ^ 2 / 2 * besselRegularAux 1 (w 0) = 3 / 2 := by
      norm_num [w, bessel_aux_zero, besselRegularAuxCoeff]
    rw [ht] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    simp only [besselPerturbationTermRow, besselPerturbationOriginWeight, if_true]
    rw [bessel_perturbation_seed_first_formula upper hs']
    dsimp only [w]
    field_simp [bessel_perturbation_leading_ne_zero upper, (Real.sqrt_pos.2 hs').ne']
    ring

/-- The constructed actual regular column has the same unit endpoint in BOTH rows. -/
theorem bessel_perturbation_solution_origin_units (first upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) :
    Tendsto (fun s : ℝ => besselPerturbationSolutionRow first upper q s /
      (besselPerturbationLeading upper * (besselPerturbationOriginWeight first s : ℂ))) (𝓝[>] 0)
        (𝓝 (if first then (3 / 2 : ℂ) else 1)) := by
  let K := (ε * besselMatchColumnConstant ^ 3 * Real.exp (4 * besselPerturbationRate ε)) /
    ‖besselPerturbationLeading upper‖
  have hM : Tendsto besselPerturbationMass (𝓝[>] 0) (𝓝 0) := by
    simpa only [bessel_perturbation_mass_zero] using
      (bessel_perturbation_mass_continuous.tendsto (0 : ℝ)).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hlim : Tendsto (fun s => K * besselPerturbationMass s) (𝓝[>] 0) (𝓝 0) := by
    simpa using hM.const_mul K
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(besselPerturbationSolutionRow first upper q s - besselPerturbationTermRow first upper (fun _ => 0) 0 s) /
        (besselPerturbationLeading upper * (besselPerturbationOriginWeight first s : ℂ))‖ ≤
          K * besselPerturbationMass s := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with s hs hs1
    have hs' : 0 < s := hs
    have hs1' : s ≤ 1 := le_of_lt hs1
    have hw : besselPerturbationOriginWeight first s = besselMatchWeight first s := by
      cases first <;> simp [besselPerturbationOriginWeight, besselMatchWeight, hs1']
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hw,
      abs_of_pos (bessel_match_weight_pos first hs')]
    have hp : 0 < ‖besselPerturbationLeading upper‖ := norm_pos_iff.mpr (bessel_perturbation_leading_ne_zero upper)
    apply (div_le_iff₀ (mul_pos hp (bessel_match_weight_pos first hs'))).2
    have hh := bessel_perturbation_solution_row_mass_error first upper hq hs'
    have heq : K * besselPerturbationMass s *
        (‖besselPerturbationLeading upper‖ * besselMatchWeight first s) =
      (ε * besselMatchColumnConstant ^ 3 * Real.exp (4 * besselPerturbationRate ε)) *
        besselPerturbationMass s * besselMatchWeight first s := by
      dsimp [K]
      field_simp
      ring
    rw [heq]
    exact hh
  have hzero := squeeze_zero_norm' hbound hlim
  have hsum := hzero.add (bessel_perturbation_seed_origin_units first upper)
  simp only [zero_add] at hsum
  convert hsum using 1
  funext s
  ring

#print axioms bessel_perturbation_solution_origin_units

end RWZ
