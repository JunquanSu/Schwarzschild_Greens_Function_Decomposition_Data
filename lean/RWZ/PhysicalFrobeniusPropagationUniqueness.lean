import RWZ.PhysicalFrobeniusPropagationGlobal

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 800000

/-- Boundary uniqueness for already constructed classical UHP solutions.
No integrability, Volterra contraction or Q<|s| hypothesis is used. The only
nonzero value needed follows from the actual unit horizon ratio limit. -/
theorem canonical_horizon_boundary_unique {V : ℝ → ℝ} (hV : Continuous V) (s : ℂ)
    (hs : 0 < s.re) {f g : ℝ → ℂ}
    (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hff : ∀ X, HasDerivAt (deriv f) ((s^2+(V X:ℂ))*f X) X)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g) ((s^2+(V X:ℂ))*g X) X)
    (hfu : Tendsto (fun X => f X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hfpu : Tendsto (fun X => deriv f X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1))
    (hgu : Tendsto (fun X => g X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hgpu : Tendsto (fun X => deriv g X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1)) : f = g := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hf0 := complex_horizon_normalized_decay hs one_ne_zero (by simpa using hfu)
  have hfp0 := complex_horizon_normalized_decay hs hs0 hfpu
  have hg0 := complex_horizon_normalized_decay hs one_ne_zero (by simpa using hgu)
  have hgp0 := complex_horizon_normalized_decay hs hs0 hgpu
  let W := fun X => deriv f X*g X-f X*deriv g X
  have hWd (X : ℝ) : HasDerivAt W 0 X := by
    convert ((hff X).mul (hg X)).sub ((hf X).mul (hgg X)) using 1
    ring
  have hWlim : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hfp0.mul hg0).sub (hf0.mul hgp0)
  have hWzero (X : ℝ) : W X = 0 := by
    have hc (Y : ℝ) : W Y = W X := is_const_of_deriv_eq_zero
      (fun Y => (hWd Y).differentiableAt) (fun Y => (hWd Y).deriv) Y X
    have hl : Tendsto W atBot (𝓝 (W X)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hc Y).symm))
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
  have hh' (X : ℝ) : HasDerivAt h (c*deriv g X) X := (hg X).const_mul c
  have hhd : deriv h = fun X => c*deriv g X := funext (fun X => (hh' X).deriv)
  have hhdd (X : ℝ) : HasDerivAt (deriv h) ((s^2+(V X:ℂ))*h X) X := by
    rw [hhd]
    convert (hgg X).const_mul c using 1
    dsimp [h]
    ring
  have hfh : f = h := complex_scalar_ode_initial_unique (by fun_prop) hf hff
    (fun X => (hh' X).differentiableAt.hasDerivAt) hhdd X0 hc0 (by rw [hhd]; exact hc1)
  have hlim : Tendsto (fun X => f X/Complex.exp (s*(X:ℂ))) atBot (𝓝 c) := by
    have ht := hgu.const_mul c
    simp only [mul_one] at ht
    convert ht using 1
    funext X
    rw [hfh]
    dsimp [h]
    ring
  have hc : c = 1 := tendsto_nhds_unique hlim hfu
  funext X
  rw [hfh]
  change c*g X = g X
  rw [hc,one_mul]

end RWZ
