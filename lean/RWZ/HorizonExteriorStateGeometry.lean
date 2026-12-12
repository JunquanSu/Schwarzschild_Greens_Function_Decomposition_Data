import RWZ.HorizonExteriorStateSheet

/-! Global differential and real-anchor dictionaries for the selected
strip inverse; its derivative is derived from the proved Log identity. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_state_rho_derivative {X : ℂ} (hX : X∈horizonExteriorStateStrip) :
    HasDerivAt horizonExteriorStateRho
      ((horizonExteriorStateRho X-1)/horizonExteriorStateRho X) X := by
  let ρ := horizonExteriorStateRho X
  have hs := (horizon_exterior_state_inverse hX).1
  have hρ := exterior_slit_rho_ne_zero hs
  have hρ1 := Complex.slitPlane_ne_zero hs
  change ρ≠0 at hρ
  change ρ-1≠0 at hρ1
  have hd := (horizon_exterior_state_rho_analytic X hX).differentiableAt.hasDerivAt
  have hc := (exterior_tortoise_strict_derivative ρ hs).hasDerivAt.comp X hd
  have he : (fun Y => exteriorComplexTortoise (horizonExteriorStateRho Y)) =ᶠ[𝓝 X] id := by
    filter_upwards [horizon_exterior_state_strip_open.mem_nhds hX] with Y hY
    exact (horizon_exterior_state_inverse hY).2
  have hh : HasDerivAt id ((1+(ρ-1)⁻¹)*deriv horizonExteriorStateRho X) X :=
    hc.congr_of_eventuallyEq he.symm
  have hv := hh.unique (hasDerivAt_id X)
  have hval : deriv horizonExteriorStateRho X=(ρ-1)/ρ := by
    apply (eq_div_iff hρ).mpr
    field_simp [hρ1] at hv
    linear_combination hv
  simpa only [hval] using hd

theorem horizon_exterior_state_rho_real (X : ℝ) :
    horizonExteriorStateRho (X:ℂ)=(exteriorRho X:ℂ) := by
  have hi := horizon_exterior_state_inverse (X:=(X:ℂ)) (by
    change -Real.pi<0 ∧ (0:ℝ)<Real.pi
    exact ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩)
  exact exterior_tortoise_real_unique hi.1 hi.2

end RWZ
