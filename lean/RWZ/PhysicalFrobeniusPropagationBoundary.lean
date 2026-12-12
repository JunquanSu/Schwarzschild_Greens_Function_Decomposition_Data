import RWZ.PhysicalFrobeniusPropagationUniqueness

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-- Both horizon boundary components survive the finite-interval extension,
for every nonresonant nonzero parameter. No Volterra estimate is needed. -/
theorem continued_horizon_unit_state {V : ℝ → ℝ} (hV : Continuous V) (w : ℕ → ℂ)
    (a M : ℝ) (ha : a < M) (s : ℂ) (hs0 : s ≠ 0) (hw0 : w 0 = 0)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hdom : ∀ X < M, R*Real.exp X < 1)
    (hsource : ∀ X < M, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    Tendsto (fun X => continuedHorizon V w a s X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (continuedHorizon V w a s) X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1) := by
  have he := continued_horizon_eq_patch hV w a M ha s hw0 hs hC hR hw hdom hsource
  constructor
  · apply (physical_frobenius_horizon_unit w s hC hR hw).congr'
    filter_upwards [eventually_lt_atBot M] with X hX
    rw [he hX]
  · apply (physical_frobenius_horizon_state_unit w s hs0 hC hR hw).congr'
    filter_upwards [eventually_lt_atBot M] with X hX
    have hlocal : R*‖-Complex.exp (X:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using hdom X hX
    have hfd := (physical_frobenius_horizon_derivative w s X hC hR hw hlocal).comp_ofReal
    have hevent : continuedHorizon V w a s =ᶠ[𝓝 X] (fun Y : ℝ => physicalFrobeniusHorizon w s Y) := by
      filter_upwards [eventually_lt_nhds hX] with Y hY
      exact he hY
    rw [hevent.deriv_eq,hfd.deriv]

theorem positive_parameter_nonresonant (s : ℂ) (hs : 0 < s.re) :
    s ≠ 0 ∧ ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0 := by
  refine ⟨by intro he; simp [he] at hs,?_⟩
  intro m hm he
  have hr := congrArg Complex.re he
  simp at hr
  have hn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  linarith

/-- The constructed canonical UHP solution is unique without a mass cutoff.
The two unit limits are boundary data and are separately proved above. -/
theorem continued_horizon_uhp_unique {V : ℝ → ℝ} (hV : Continuous V) (w : ℕ → ℂ)
    (a M : ℝ) (ha : a < M) (s : ℂ) (hs : 0 < s.re) (hw0 : w 0 = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hdom : ∀ X < M, R*Real.exp X < 1)
    (hsource : ∀ X < M, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ))
    {f : ℝ → ℂ} (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hff : ∀ X, HasDerivAt (deriv f) ((s^2+(V X:ℂ))*f X) X)
    (hfu : Tendsto (fun X => f X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hfpu : Tendsto (fun X => deriv f X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1)) :
    f = continuedHorizon V w a s := by
  obtain ⟨hs0,hnon⟩ := positive_parameter_nonresonant s hs
  have hu := continued_horizon_unit_state hV w a M ha s hs0 hw0 hnon hC hR hw hdom hsource
  exact canonical_horizon_boundary_unique hV s hs hf hff
    (fun X => (continued_horizon_derivative hV w a s X).differentiableAt.hasDerivAt)
    (fun X => continued_horizon_second_derivative hV w a s X) hfu hfpu hu.1 hu.2

/-- Comparison to the earlier Volterra implementation is intentionally
restricted to that implementation's current domain. Canonical existence,
uniqueness and all-N residues above have no such mass restriction. -/
theorem continued_horizon_eq_volterra {V : ℝ → ℝ} (hV : Continuous V) (hVi : MeasureTheory.Integrable V)
    (w : ℕ → ℂ) (a M : ℝ) (ha : a < M) (s : ℂ) (hs : 0 < s.re)
    (hsmall : potentialMass V < ‖s‖) (hw0 : w 0 = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hdom : ∀ X < M, R*Real.exp X < 1)
    (hsource : ∀ X < M, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    continuedHorizon V w a s = complexHorizonIN V s := by
  obtain ⟨hs0,hnon⟩ := positive_parameter_nonresonant s hs
  have hu := continued_horizon_unit_state hV w a M ha s hs0 hw0 hnon hC hR hw hdom hsource
  exact complex_horizon_in_ode_unique hs hVi hsmall hV
    (fun X => (continued_horizon_derivative hV w a s X).differentiableAt.hasDerivAt)
    (fun X => continued_horizon_second_derivative hV w a s X) hu.1 hu.2

end RWZ
