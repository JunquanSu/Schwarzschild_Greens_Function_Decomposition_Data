import RWZ.Convergence

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

/-- Dirichlet's test for the ordinary improper integral p(x)/x, from an
explicit bounded primitive. This is not absolute Lebesgue integrability. -/
theorem bounded_primitive_integral_converges {P p : ℝ → ℝ} {a C : ℝ}
    (ha : 0 < a) (hP : Continuous P) (hp : Continuous p)
    (hder : ∀ x, a ≤ x → HasDerivAt P (p x) x)
    (hbound : ∀ x, a ≤ x → |P x| ≤ C) :
    ∃ l : ℝ, Tendsto (fun B => ∫ x in a..B, p x/x) atTop (𝓝 l) := by
  have hPow : IntegrableOn (fun x : ℝ => x^(-2:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hg : IntegrableOn (fun x : ℝ => P x/x^2) (Ioi a) := by
    apply (hPow.const_mul C).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hb := hbound x hx.le
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg x)]
    have he : C*x^(-2:ℝ) = C/x^2 := by
      rw [Real.rpow_neg hx0.le,Real.rpow_two]
      rfl
    rw [he]
    exact div_le_div_of_nonneg_right hb (sq_nonneg x)
  have hfinite (B : ℝ) (hB : a ≤ B) :
      (∫ x in a..B, p x/x) = P B/B-P a/a+(∫ x in a..B, P x/x^2) := by
    have hn (x : ℝ) (hx : x ∈ Set.uIcc a B) : x ≠ 0 := by
      rw [uIcc_of_le hB] at hx
      exact ne_of_gt (lt_of_lt_of_le ha hx.1)
    have hu (x : ℝ) (hx : x ∈ Set.uIcc a B) : HasDerivAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) x := by
      simpa using hasDerivAt_inv (hn x hx)
    have hv (x : ℝ) (hx : x ∈ Set.uIcc a B) : HasDerivAt P (p x) x := by
      apply hder x
      have hx' : x ∈ Icc a B := by simpa only [uIcc_of_le hB] using hx
      exact hx'.1
    have hint : IntervalIntegrable (fun x : ℝ => -(x^2)⁻¹) volume a B := by
      apply ContinuousOn.intervalIntegrable
      exact ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hn x hx))).neg
    have hh := integral_mul_deriv_eq_deriv_mul hu hv hint (hp.intervalIntegrable a B)
    simpa [div_eq_mul_inv, mul_comm, neg_mul, intervalIntegral.integral_neg] using hh
  have hsmall : Tendsto (fun B => P B/B) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := -C) (B := C) ?_ ?_ tendsto_id
    · filter_upwards [eventually_ge_atTop a] with x hx
      exact (abs_le.mp (hbound x hx)).1
    · filter_upwards [eventually_ge_atTop a] with x hx
      exact (abs_le.mp (hbound x hx)).2
  have hlast := intervalIntegral_tendsto_integral_Ioi a hg tendsto_id
  refine ⟨-(P a/a)+(∫ x in Ioi a, P x/x^2), ?_⟩
  have hl := (hsmall.sub_const (P a/a)).add hlast
  simp only [zero_sub] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop a] with B hB
  exact (hfinite B hB).symm
/-- The exact oscillatory leading model used at the PIA ultraviolet front
has an ordinary (not merely Abel-regularized) improper integral. -/
theorem cosine_over_x_converges (a b : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    ∃ l : ℝ, Tendsto (fun B => ∫ x in a..B, cos (b*x)/x) atTop (𝓝 l) := by
  apply bounded_primitive_integral_converges (P := fun x => sin (b*x)/b)
    (C := 1/|b|) ha (by fun_prop) (by fun_prop)
  · intro x hx
    have h := ((hasDerivAt_sin (b*x)).comp x ((hasDerivAt_id x).const_mul b)).div_const b
    simpa [hb] using h
  · intro x hx
    rw [abs_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one (b*x)) (abs_nonneg b)
end RWZ
