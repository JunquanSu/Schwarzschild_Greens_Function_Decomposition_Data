import RWZ.OriginFrobeniusClassical

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual derivative in X: D_X=(rho-1)/rho D_rho. -/
noncomputable def originRegularXState (L : ℝ) (ν ρ : ℂ) : ℂ :=
  (ρ-1)/ρ*deriv (originRegularPhysical L ν) ρ

theorem origin_regular_xstate_identity (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) (h0 : ρ ≠ 0) :
    originRegularXState L ν ρ = (ρ-1)*
      (3*ρ*originRegularSum L ν ρ+ρ^2*deriv (originRegularSum L ν) ρ) := by
  rw [originRegularXState,origin_regular_physical_deriv L ν ρ hρ]
  field_simp
  ring

theorem origin_regular_physical_x_ode (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) (h0 : ρ ≠ 0) :
    (ρ-1)/ρ*deriv (originRegularXState L ν) ρ =
      (ν^2+complexRWPotential L ρ)*originRegularPhysical L ν ρ := by
  have ha := origin_regular_physical_analytic L ν ρ hρ
  have hA := ((hasDerivAt_id ρ).sub_const 1).div (hasDerivAt_id ρ) h0
  have hd := hA.mul ha.deriv.differentiableAt.hasDerivAt
  change (ρ-1)/ρ*deriv (fun z => (z-1)/z*deriv (originRegularPhysical L ν) z) ρ = _
  simp only [id_eq,one_mul,mul_one] at hd
  rw [hd.deriv]
  apply sub_eq_zero.mp
  calc
    _ = originRWClearedResidual L ν ρ (originRegularPhysical L ν ρ)
        (deriv (originRegularPhysical L ν) ρ)
        (deriv (deriv (originRegularPhysical L ν)) ρ)/ρ^4 := by
      unfold complexRWPotential originRWClearedResidual
      field_simp [h0]
      ring
    _ = 0 := by rw [origin_regular_physical_radial_ode L ν ρ hρ h0,zero_div]

theorem origin_local_convergence (L : ℝ) (ν : ℂ) :
    ∀ᶠ ρ : ℂ in 𝓝 0, originCoefficientScale L ν*‖ρ‖ < 1 := by
  have hc : ContinuousAt (fun z : ℂ => originCoefficientScale L ν*‖z‖) 0 := by fun_prop
  exact hc.eventually_lt_const (by simp)

theorem origin_regular_value_unit (L : ℝ) (ν : ℂ) :
    Tendsto (fun ρ => originRegularPhysical L ν ρ/ρ^3) (𝓝[≠] 0) (𝓝 1) := by
  have hg := (origin_regular_sum_analytic L ν 0 (by simp)).continuousAt.tendsto
  rw [origin_regular_sum_zero] at hg
  apply (hg.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have h0 : ρ ≠ 0 := hρ
  dsimp [originRegularPhysical]
  field_simp

theorem origin_regular_radial_row_unit (L : ℝ) (ν : ℂ) :
    Tendsto (fun ρ => deriv (originRegularPhysical L ν) ρ/ρ^2) (𝓝[≠] 0) (𝓝 3) := by
  have ha := origin_regular_sum_analytic L ν 0 (by simp)
  have hc : ContinuousAt (fun ρ => 3*originRegularSum L ν ρ+
      ρ*deriv (originRegularSum L ν) ρ) 0 := by
    exact (ha.continuousAt.const_mul 3).add (continuousAt_id.mul ha.deriv.continuousAt)
  have ht : Tendsto (fun ρ => 3*originRegularSum L ν ρ+
      ρ*deriv (originRegularSum L ν) ρ) (𝓝[≠] 0) (𝓝 3) := by
    simpa only [origin_regular_sum_zero,zero_mul,add_zero,mul_one] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [(origin_local_convergence L ν).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ρ hρ h0
  rw [origin_regular_physical_deriv L ν ρ hρ]
  have hn : ρ ≠ 0 := h0
  field_simp
  ring

theorem origin_regular_x_row_unit (L : ℝ) (ν : ℂ) :
    Tendsto (fun ρ => originRegularXState L ν ρ/ρ) (𝓝[≠] 0) (𝓝 (-3)) := by
  have hi : Tendsto (fun ρ : ℂ => ρ-1) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa using (tendsto_id.sub_const 1 : Tendsto (fun ρ : ℂ => ρ-1) (𝓝 0) _).mono_left nhdsWithin_le_nhds
  have ht := hi.mul (origin_regular_radial_row_unit L ν)
  norm_num only [neg_mul,one_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have h0 : ρ ≠ 0 := hρ
  unfold originRegularXState
  field_simp
  left
  ring

end RWZ
