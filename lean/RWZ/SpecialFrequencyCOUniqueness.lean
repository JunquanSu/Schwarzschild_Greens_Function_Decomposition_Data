import RWZ.ExteriorJostBoundaryUnique

/-! Closed LEFT damping, including the oscillatory endpoint. Both rows are
required. Re z<0 is deliberately excluded. This is not growing-real-infinity
uniqueness. -/
namespace RWZ
open Set Filter
open scoped Topology

theorem co_closed_unit_unique {a : ℝ → ℂ} (ha : Continuous a) (z : ℂ)
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) {f g : ℝ → ℂ}
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hff : ∀ X, HasDerivAt (deriv f) (a X*f X) X)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g) (a X*g X) X)
    (hfu : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hfpu : Tendsto (fun X => deriv f X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1))
    (hgu : Tendsto (fun X => g X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hgpu : Tendsto (fun X => deriv g X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) : f = g := by
  let W := fun X => deriv f X*g X-f X*deriv g X
  let B := fun X => (deriv f X/(z*Complex.exp (z*(X:ℂ))))*
      (g X/Complex.exp (z*(X:ℂ))) - (f X/Complex.exp (z*(X:ℂ)))*
      (deriv g X/(z*Complex.exp (z*(X:ℂ))))
  have hB : Tendsto B atBot (𝓝 0) := by
    simpa only [mul_one,sub_self] using (hfpu.mul hgu).sub (hfu.mul hgpu)
  have hbound : ∀ᶠ X in atBot, ‖W X‖ ≤ ‖z‖*‖B X‖ := by
    filter_upwards [eventually_le_atBot (0:ℝ)] with X hX
    have he : ‖Complex.exp (z*(X:ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        using mul_nonpos_of_nonneg_of_nonpos hz hX
    have hid : W X = z*Complex.exp (z*(X:ℂ))^2*B X := by
      dsimp [W,B]
      field_simp [hz0,Complex.exp_ne_zero]
      <;> ring
    rw [hid,norm_mul,norm_mul,norm_pow]
    have hs : ‖Complex.exp (z*(X:ℂ))‖^2 ≤ 1 := by nlinarith [norm_nonneg (Complex.exp (z*(X:ℂ)))]
    calc
      _ ≤ ‖z‖*1*‖B X‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (norm_nonneg z)) (norm_nonneg _)
      _ = _ := by ring
  have hWlim : Tendsto W atBot (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg (W X))) hbound
    simpa using hB.norm.const_mul ‖z‖
  have hWd (X : ℝ) : HasDerivAt W 0 X := by
    convert ((hff X).mul (hg X)).sub ((hf X).mul (hgg X)) using 1
    ring
  have hWzero (X : ℝ) : W X = 0 := by
    have hc := is_const_of_deriv_eq_zero (fun Y => (hWd Y).differentiableAt)
      (fun Y => (hWd Y).deriv)
    have hl : Tendsto W atBot (𝓝 (W X)) :=
      tendsto_const_nhds.congr (fun Y => (hc Y X).symm)
    exact tendsto_nhds_unique hl hWlim
  obtain ⟨X0,hX0⟩ := (hgu.eventually_ne (by norm_num : (1:ℂ) ≠ 0)).exists
  have hgne : g X0 ≠ 0 := by intro he; simp [he] at hX0
  let c := f X0/g X0
  have hc0 : f X0 = c*g X0 := by dsimp [c]; exact (div_mul_cancel₀ _ hgne).symm
  have hc1 : deriv f X0 = c*deriv g X0 := by
    dsimp [c]
    field_simp
    exact sub_eq_zero.mp (hWzero X0)
  let h := fun X => c*g X
  have hh (X : ℝ) : HasDerivAt h (c*deriv g X) X := (hg X).const_mul c
  have hhd : deriv h = fun X => c*deriv g X := funext (fun X => (hh X).deriv)
  have hhh (X : ℝ) : HasDerivAt (deriv h) (a X*h X) X := by
    rw [hhd]
    convert (hgg X).const_mul c using 1
    dsimp [h]
    ring
  have hfh := complex_scalar_ode_initial_unique ha hf hff
    (fun X => (hh X).differentiableAt.hasDerivAt) hhh X0 hc0
    (by rw [hhd]; exact hc1)
  have hlim : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 c) := by
    have ht := hgu.const_mul c
    simp only [mul_one] at ht
    convert ht using 1
    funext X
    rw [hfh]
    dsimp [h]
    ring
  have hc : c = 1 := tendsto_nhds_unique hlim hfu
  rw [hfh]
  funext X
  simp [h,hc]

end RWZ
#print axioms RWZ.co_closed_unit_unique
