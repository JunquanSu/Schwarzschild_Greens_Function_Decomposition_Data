import RWZ.RightJostConnection

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex
open scoped Topology

theorem value_eq_outgoing (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) :
    value p ell σ s X = outgoingJost p ell X σ s 0 := by
  simpa [value,exteriorRayPoint] using spatial_jost_ray p ell X σ 0 s

theorem physical_up_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    let U := Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    value p ell σ s X = U.value X ∧ first p ell σ s X = deriv U.value X := by
  dsimp only
  have ho := outgoing_up_state_overlap p ell hell hX hσ hs hd
  constructor
  · exact (value_eq_outgoing p ell σ s X).trans ho.1
  · have he := (spatial_jost_derivative_ray p ell hell hX hσ
      (positive_parameter_nonresonant s hs).1 hd 0).deriv
    have hx : exteriorRayPoint X 0 σ 0 = (X:ℂ) := by simp [exteriorRayPoint]
    rw [hx] at he
    exact he.trans ho.2

theorem physical_horizon_value (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 < s.re) :
    horizonValue p ell hell s =
      (Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
        (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1).value := by
  let d := horizonArcExpansion p ell hell
  have hdV : d.V = physicalPotential p ell := horizon_state_bounds_expansion_potential p ell hell
  have hVi : MeasureTheory.Integrable d.V := by rw [hdV]; exact (physical_potential_properties p ell hell).2.1
  have he := upper_kernel_canonical_eq d hVi s hs
  change canonicalHorizon d s = complexHorizonIN (physicalPotential p ell) s
  simpa only [hdV] using he

theorem connectionA_physical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) :
    let I := Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    let U := Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    connectionA p ell hell σ s = denominator I U/(-2*s) := by
  dsimp only
  unfold connectionA
  rw [physical_horizon_value p ell hell hs,
    (physical_up_state p ell hell hσ hs hd (by norm_num : (0:ℝ) < 1)).1,
    (physical_up_state p ell hell hσ hs hd (by norm_num : (0:ℝ) < 1)).2]
  rw [←wronskianAt,wronskianAt_eq_denominator]

theorem connectionA_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) : connectionA p ell hell σ s ≠ 0 := by
  rw [connectionA_physical p ell hell hσ hs hd]
  exact div_ne_zero (Volt.physical_all_UHP_W_nonzero p ell hell hs)
    (mul_ne_zero (by norm_num) (positive_parameter_nonresonant s hs).1)

noncomputable def fullQuotient (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  horizonValue p ell hell s (min X Y)*value p ell σ s (max X Y)/
    RWZ.wronskian (horizonValue p ell hell s 1) (deriv (horizonValue p ell hell s) 1)
      (value p ell σ s 1) (first p ell σ s 1)

noncomputable def directSplit (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  value p ell (-σ) (-s) (min X Y)*value p ell σ s (max X Y)/(-2*s)

noncomputable def reflectedSplit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  (connectionB p ell hell σ s/connectionA p ell hell σ s)*
    value p ell σ s X*value p ell σ s Y/(-2*s)

theorem full_eq_direct_add_reflected (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hA : connectionA p ell hell σ s ≠ 0)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    fullQuotient p ell hell σ s X Y = directSplit p ell σ s X Y+reflectedSplit p ell hell σ s X Y := by
  have hm : 0 < min X Y := lt_min hX hY
  have hc := (actual_connection p ell hell hσ hs hd hm).1
  have hden : RWZ.wronskian (horizonValue p ell hell s 1) (deriv (horizonValue p ell hell s) 1)
      (value p ell σ s 1) (first p ell σ s 1) = connectionA p ell hell σ s*(-2*s) := by
    unfold connectionA
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hs)).symm
  unfold fullQuotient directSplit reflectedSplit
  rw [hden,hc]
  rcases le_total X Y with h|h
  · rw [min_eq_left h,max_eq_right h]
    field_simp [hs,hA]
    ring
  · rw [min_eq_right h,max_eq_left h]
    field_simp [hs,hA]
    ring

theorem full_physical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) {X Y : ℝ} (hX : 0 < X) (_hY : 0 < Y) :
    fullQuotient p ell hell σ s X Y = upperPhysicalKernel p ell hell s hs X Y := by
  unfold fullQuotient
  rw [physical_horizon_value p ell hell hs,
    (physical_up_state p ell hell hσ hs hd (lt_max_of_lt_left hX)).1,
    (physical_up_state p ell hell hσ hs hd (by norm_num : (0:ℝ) < 1)).1,
    (physical_up_state p ell hell hσ hs hd (by norm_num : (0:ℝ) < 1)).2]
  rw [←wronskianAt,wronskianAt_eq_denominator]
  rfl

theorem physical_split (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    upperPhysicalKernel p ell hell s hs X Y =
      directSplit p ell σ s X Y+reflectedSplit p ell hell σ s X Y := by
  rw [←full_physical p ell hell hσ hs hd hX hY]
  exact full_eq_direct_add_reflected p ell hell hσ (positive_parameter_nonresonant s hs).1
    hd (connectionA_nonzero p ell hell hσ hs hd) hX hY

end RWZ.RightJost
