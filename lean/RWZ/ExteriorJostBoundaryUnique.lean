import RWZ.ExteriorJostSpaceODE
import RWZ.ComplexHorizonLocal

/-! Two-row boundary uniqueness on a LEFT halfline. Adapted from the
already proved whole-line Wronskian argument; no mass cutoff or zero-free
solution premise. Used after reflecting the positive real exterior. -/
namespace RWZ.ExteriorJost
open Set Filter
open scoped Topology

theorem left_unit_state_unique {a : ℝ → ℂ} (ha : Continuous a) (M : ℝ) (s : ℂ)
    (hs : 0 < s.re) {f g : ℝ → ℂ}
    (hf : ∀ X < M, HasDerivAt f (deriv f X) X)
    (hff : ∀ X < M, HasDerivAt (deriv f) ((a X)*f X) X)
    (hg : ∀ X < M, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X < M, HasDerivAt (deriv g) ((a X)*g X) X)
    (hfu : Tendsto (fun X => f X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hfpu : Tendsto (fun X => deriv f X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1))
    (hgu : Tendsto (fun X => g X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hgpu : Tendsto (fun X => deriv g X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1)) : EqOn f g (Iio M) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hf0 := complex_horizon_normalized_decay hs one_ne_zero (by simpa using hfu)
  have hfp0 := complex_horizon_normalized_decay hs hs0 hfpu
  have hg0 := complex_horizon_normalized_decay hs one_ne_zero (by simpa using hgu)
  have hgp0 := complex_horizon_normalized_decay hs hs0 hgpu
  let W := fun X => deriv f X*g X-f X*deriv g X
  have hWd (X : ℝ) (hX : X < M) : HasDerivAt W 0 X := by
    convert ((hff X hX).mul (hg X hX)).sub ((hf X hX).mul (hgg X hX)) using 1
    ring
  have hWlim : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hfp0.mul hg0).sub (hf0.mul hgp0)
  have hWzero (X : ℝ) (hX : X < M) : W X = 0 := by
    have hc (Y : ℝ) (hY : Y < M) : W Y = W X :=
      isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
        (fun Y hY => (hWd Y hY).differentiableAt.differentiableWithinAt)
        (fun Y hY => (hWd Y hY).deriv) hY hX
    have hl : Tendsto W atBot (𝓝 (W X)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot M] with Y hY
      exact (hc Y hY).symm
    exact tendsto_nhds_unique hl hWlim
  obtain ⟨X0,hXM,hX0⟩ := ((eventually_lt_atBot M).and
    (hgu.eventually_ne (by norm_num : (1:ℂ) ≠ 0))).exists
  have hgne : g X0 ≠ 0 := by intro he; simp [he] at hX0
  let c := f X0/g X0
  have hc0 : f X0 = c*g X0 := by dsimp [c]; exact (div_mul_cancel₀ _ hgne).symm
  have hc1 : deriv f X0 = c*deriv g X0 := by
    dsimp [c]
    field_simp
    exact sub_eq_zero.mp (hWzero X0 hXM)
  let h := fun X => c*g X
  have hh' (X : ℝ) (hX : X < M) : HasDerivAt h (c*deriv g X) X := (hg X hX).const_mul c
  have hhdd (X : ℝ) (hX : X < M) : HasDerivAt (deriv h) (a X*h X) X := by
    have he : deriv h =ᶠ[𝓝 X] (fun Y => c*deriv g Y) := by
      filter_upwards [eventually_lt_nhds hX] with Y hY
      exact (hh' Y hY).deriv
    convert ((hgg X hX).const_mul c).congr_of_eventuallyEq he using 1
    dsimp [h]
    ring
  have hfh : EqOn f h (Iio M) := complex_scalar_ode_initial_unique_left ha M hf hff
    (fun X hX => (hh' X hX).differentiableAt.hasDerivAt) hhdd X0 hXM hc0
    (by rw [(hh' X0 hXM).deriv]; exact hc1)
  have hlim : Tendsto (fun X => f X/Complex.exp (s*(X:ℂ))) atBot (𝓝 c) := by
    have ht := hgu.const_mul c
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot M] with X hX
    rw [hfh hX]
    dsimp [h]
    ring
  have hc : c = 1 := tendsto_nhds_unique hlim hfu
  intro X hX
  rw [hfh hX]
  change c*g X = g X
  rw [hc,one_mul]

end RWZ.ExteriorJost
