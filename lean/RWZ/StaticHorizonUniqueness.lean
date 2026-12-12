import RWZ.StaticHorizonBoundary

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-- Zero-frequency matching from actual ODE and horizon state limits.
Wronskian constancy fixes the derivative; the quotient limit fixes the value;
the existing global IVP theorem then identifies the actual canonical field. -/
theorem static_horizon_zero_unique (d : PhysicalHorizonExpansion) (g : ℝ → ℂ)
    (hg : ∀ X, HasDerivAt g (deriv g X) X)
    (hgg : ∀ X, HasDerivAt (deriv g) ((d.V X:ℂ)*g X) X)
    (hgu : Tendsto g atBot (𝓝 1)) (hgpu : Tendsto (deriv g) atBot (𝓝 0))
    (hgn : ∀ X, g X ≠ 0) : canonicalHorizon d 0 = g := by
  let f := canonicalHorizon d 0
  have hf (X : ℝ) : HasDerivAt f (deriv f X) X :=
    (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) 0 X).differentiableAt.hasDerivAt
  have hff (X : ℝ) : HasDerivAt (deriv f) ((d.V X:ℂ)*f X) X := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using canonical_horizon_ode d 0 X
  let W := fun X => f X*deriv g X-deriv f X*g X
  have hWd (X : ℝ) : HasDerivAt W 0 X := by
    convert ((hf X).mul (hgg X)).sub ((hff X).mul (hg X)) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun X => (hWd X).differentiableAt) (fun X => (hWd X).deriv)
  have hu := static_horizon_canonical_zero_unit_state d
  have hwlim : Tendsto W atBot (𝓝 0) := by
    simpa only [one_mul,zero_mul,sub_zero] using (hu.1.mul hgpu).sub (hu.2.mul hgu)
  have hW (X : ℝ) : W X = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hconst Y X).symm))) hwlim
  have hq (X : ℝ) : HasDerivAt (fun Y => f Y/g Y) 0 X := by
    convert (hf X).div (hg X) (hgn X) using 1
    have hw := hW X
    dsimp [W] at hw
    field_simp [hgn X]
    linear_combination hw
  have hqc := is_const_of_deriv_eq_zero (fun X => (hq X).differentiableAt) (fun X => (hq X).deriv)
  have hqlim : Tendsto (fun X => f X/g X) atBot (𝓝 1) := by
    simpa only [div_one] using hu.1.div hgu one_ne_zero
  have hq0 : f 0/g 0 = 1 :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun Y => (hqc Y 0).symm))) hqlim
  have hv : f 0 = g 0 := by simpa using (div_eq_iff (hgn 0)).mp hq0
  have hd : deriv f 0 = deriv g 0 := by
    have hw := hW 0
    dsimp [W] at hw
    rw [hv] at hw
    apply mul_left_cancel₀ (hgn 0)
    linear_combination -hw
  exact complex_scalar_ode_initial_unique (Complex.continuous_ofReal.comp d.continuous)
    hf hff hg hgg 0 hv hd

end RWZ
