import RWZ.SpectralContourCompletionRectangleIntegralBounds

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Literal lower three outer edges, CLOCKWISE, keeping the two distinct
cut-bank values at their bottom meeting point. No Fourier prefactor. -/
noncomputable def lowerRectangleBoundary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y : ℝ) : ℂ :=
  -hEdge (integrand p ell hell 1 T X Y) 1 0 (goodRadius n) (-goodRadius n)-
    I*vEdge (integrand p ell hell 1 T X Y) 1 (goodRadius n) (-goodRadius n) 0-
    hEdge (integrand p ell hell (-1) T X Y) (-1) 0 (goodRadius n) (-goodRadius n)+
    I*vEdge (integrand p ell hell (-1) T X Y) (-1) (goodRadius n) (-goodRadius n) 0

/-- Strict physical late-time outer rectangle limit, derived from true
ordinary path integrals. No limiting arc or outer norm estimate is input. -/
theorem actual_lower_rectangle_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hT : |X|+|Y|<T) :
    (∀ᶠ n : ℕ in atTop,∀ (σ : ℝ),(σ=1 ∨ σ= -1) →
      IntervalIntegrable (fun x => integrand p ell hell σ T X Y (point σ x (-goodRadius n))) volume 0 (goodRadius n) ∧
      IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ (goodRadius n) y)) volume (-goodRadius n) 0) ∧
    Tendsto (fun n : ℕ => lowerRectangleBoundary p ell hell n T X Y) atTop (𝓝 0) := by
  obtain ⟨C,A,hC,_,hdata⟩ := rectangle_actual_path_data p ell hell
  let δ := T-(|X|+|Y|)
  have hδ : 0<δ := sub_pos.mpr hT
  have hevent := good_radius_atTop.eventually_ge_atTop A
  have hL1 : ∀ᶠ n : ℕ in atTop,∀ (σ : ℝ),(σ=1 ∨ σ= -1) →
      IntervalIntegrable (fun x => integrand p ell hell σ T X Y (point σ x (-goodRadius n))) volume 0 (goodRadius n) ∧
      IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ (goodRadius n) y)) volume (-goodRadius n) 0 := by
    filter_upwards [hevent] with n hn σ hσ
    have hd := hdata n hn σ hσ T X Y
    exact ⟨hd.1,hd.2.1⟩
  have hExp : Tendsto (fun n : ℕ => C*Real.exp (-(δ*goodRadius n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (good_radius_atTop.const_mul_atTop hδ)).const_mul C
  have hInv : Tendsto (fun n : ℕ => C/goodRadius n/δ) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp good_radius_atTop).const_mul (C/δ)
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,mul_assoc,mul_comm,mul_left_comm] using hh
  have hBottom (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      Tendsto (fun n : ℕ => hEdge (integrand p ell hell σ T X Y) σ 0 (goodRadius n) (-goodRadius n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hExp
    filter_upwards [hevent] with n hn
    exact rectangle_bottom_integral_bound _ (good_radius_positive n) (hdata n hn σ hσ T X Y).2.2.1
  have hVertical (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      Tendsto (fun n : ℕ => vEdge (integrand p ell hell σ T X Y) σ (goodRadius n) (-goodRadius n) 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hInv
    filter_upwards [hevent] with n hn
    have hd := hdata n hn σ hσ T X Y
    exact rectangle_vertical_integral_bound _ hδ (div_nonneg hC.le (good_radius_positive n).le)
      (good_radius_positive n).le hd.2.1 hd.2.2.2
  refine ⟨hL1,?_⟩
  have hh := (((hBottom 1 (Or.inl rfl)).neg.sub ((hVertical 1 (Or.inl rfl)).const_mul I)).sub
    (hBottom (-1) (Or.inr rfl))).add ((hVertical (-1) (Or.inr rfl)).const_mul I)
  simpa only [lowerRectangleBoundary,neg_zero,mul_zero,sub_zero,add_zero] using hh

end RWZ.SpectralContourCompletion
