import RWZ.Jordan
import RWZ.Convergence

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

/-- Angular density includes the contour Jacobian. Applies to either bank separately. -/
theorem arc_integral_bound {F : ℝ → ℂ} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hF : IntervalIntegrable F volume 0 π)
    (hbound : ∀ θ ∈ Icc 0 π, ‖F θ‖ ≤ C*exp (-a*sin θ)) :
    ‖∫ θ in (0:ℝ)..π, F θ‖ ≤ C*(π/a) := by
  calc
    ‖∫ θ in (0:ℝ)..π, F θ‖ ≤ ∫ θ in (0:ℝ)..π, ‖F θ‖ :=
      norm_integral_le_integral_norm pi_pos.le
    _ ≤ ∫ θ in (0:ℝ)..π, C*exp (-a*sin θ) := by
      apply integral_mono_on pi_pos.le hF.norm
        (by apply Continuous.intervalIntegrable; fun_prop) hbound
    _ = C*(∫ θ in (0:ℝ)..π, exp (-a*sin θ)) := integral_const_mul _ _
    _ ≤ C*(π/a) := mul_le_mul_of_nonneg_left (jordan_bound a ha) hC

/-- Actual limit of the exact angular majorant, with no fixed-angle shortcut. -/
theorem jordan_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => ∫ θ in (0:ℝ)..π, exp (-(δ*R)*sin θ)) atTop (𝓝 0) := by
  apply _root_.squeeze_zero' (g := fun R => π/(δ*R)) ?_ ?_ ?_
  · exact Eventually.of_forall fun R => integral_nonneg_of_forall pi_pos.le (fun θ => (exp_pos _).le)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact jordan_bound (δ*R) (mul_pos hδ hR)
  · exact (tendsto_id.const_mul_atTop hδ).const_div_atTop π

/-- Explicit conditional contour consequence, for a parameterized angular density.
Physical RWZ estimates are NOT established by this theorem. -/
theorem arc_tendsto_of_envelope {F : ℝ → ℝ → ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hi : ∀ᶠ R in atTop, IntervalIntegrable (F R) volume 0 π)
    (hb : ∀ᶠ R in atTop, ∀ θ ∈ Icc 0 π, ‖F R θ‖ ≤ C*exp (-(δ*R)*sin θ)) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, F R θ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply _root_.squeeze_zero' (g := fun R => C*(π/(δ*R))) (Eventually.of_forall fun R => norm_nonneg _) ?_ ?_
  · filter_upwards [hi,hb,eventually_gt_atTop (0:ℝ)] with R hi hb hR
    exact arc_integral_bound hC (mul_pos hδ hR) hi hb
  · simpa using ((tendsto_id.const_mul_atTop hδ).const_div_atTop π).const_mul C

/-- Standard upper semicircle, and its positively oriented tangent. -/
noncomputable def upperCircle (R θ : ℝ) : ℂ := R * Complex.exp (Complex.I * θ)

/-- The exact free Fourier-cancelled front, before inversion factor 1/(2 pi). -/
theorem free_upper_front (R : ℝ) (hR : R ≠ 0) :
    (∫ θ in (0:ℝ)..π,
      (1/(2*Complex.I*upperCircle R θ))*(Complex.I*upperCircle R θ)) = (π/2 : ℂ) := by
  have hθ (θ : ℝ) : upperCircle R θ ≠ 0 := by
    unfold upperCircle
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR) (Complex.exp_ne_zero _)
  have he : (fun θ : ℝ => (1/(2*Complex.I*upperCircle R θ))*(Complex.I*upperCircle R θ)) =
      (fun _ : ℝ => (1/2 : ℂ)) := by
    funext θ
    field_simp [hθ θ, Complex.I_ne_zero]
    ring
  rw [he, intervalIntegral.integral_const]
  simp [Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv]
/-- Absolute angular integrals vanish under the same pointwise envelope. -/
theorem absolute_arc_tendsto_of_envelope {F : ℝ → ℝ → ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hi : ∀ᶠ R in atTop, IntervalIntegrable (F R) volume 0 π)
    (hb : ∀ᶠ R in atTop, ∀ θ ∈ Icc 0 π, ‖F R θ‖ ≤ C*exp (-(δ*R)*sin θ)) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, ‖F R θ‖) atTop (𝓝 0) := by
  apply _root_.squeeze_zero' (g := fun R => C*(π/(δ*R))) ?_ ?_ ?_
  · exact Eventually.of_forall fun R => integral_nonneg_of_forall pi_pos.le (fun θ => norm_nonneg _)
  · filter_upwards [hi,hb,eventually_gt_atTop (0:ℝ)] with R hi hb hR
    calc
      _ ≤ ∫ θ in (0:ℝ)..π, C*exp (-(δ*R)*sin θ) := by
        apply integral_mono_on pi_pos.le hi.norm
          (by apply Continuous.intervalIntegrable; fun_prop) hb
      _ = C*(∫ θ in (0:ℝ)..π, exp (-(δ*R)*sin θ)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (jordan_bound (δ*R) (mul_pos hδ hR)) hC
  · simpa using ((tendsto_id.const_mul_atTop hδ).const_div_atTop π).const_mul C
end RWZ
