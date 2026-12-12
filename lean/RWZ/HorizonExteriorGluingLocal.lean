import RWZ.HorizonExteriorGluingGeometry

/-! Genuine inverse-function-theorem germ of the principal tortoise map.
The inverse is constructed before either physical branch is identified. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_tortoise_derivative_ne_zero {ρ : ℂ} (hs : ρ-1∈Complex.slitPlane) :
    1+(ρ-1)⁻¹≠0 := by
  have hρ := exterior_slit_rho_ne_zero hs
  have hρ1 := Complex.slitPlane_ne_zero hs
  have he : 1+(ρ-1)⁻¹=ρ/(ρ-1) := by field_simp
  rw [he]
  exact div_ne_zero hρ hρ1

/-- Actual locally analytic inverse, with an open neighborhood on BOTH sides
of any boundary point whose radial root avoids the principal Log cut. -/
theorem horizon_exterior_local_analytic_inverse {ρ : ℂ} (hs : ρ-1∈Complex.slitPlane) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧
      AnalyticOnNhd ℂ g (Metric.ball (exteriorComplexTortoise ρ) r) ∧
      g (exteriorComplexTortoise ρ)=ρ ∧
      ∀ X∈Metric.ball (exteriorComplexTortoise ρ) r,
        g X-1∈Complex.slitPlane ∧ exteriorComplexTortoise (g X)=X := by
  let hf := exterior_tortoise_strict_derivative ρ hs
  let hdn := horizon_exterior_tortoise_derivative_ne_zero hs
  let he := hf.hasStrictFDerivAt_equiv hdn
  let e := he.toPartialHomeomorph exteriorComplexTortoise
  let g : ℂ → ℂ := e.symm
  have ha : ρ∈e.source := he.mem_toPartialHomeomorph_source
  have hx : exteriorComplexTortoise ρ∈e.target := e.map_source ha
  have hg0 : g (exteriorComplexTortoise ρ)=ρ := e.left_inv ha
  have hgc : ContinuousAt g (exteriorComplexTortoise ρ) := e.continuousAt_symm hx
  have hslit : ∀ᶠ X in 𝓝 (exteriorComplexTortoise ρ), g X-1∈Complex.slitPlane := by
    have ht : Tendsto g (𝓝 (exteriorComplexTortoise ρ)) (𝓝 ρ) := by
      simpa only [hg0] using hgc.tendsto
    exact ht.eventually ((Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).mem_nhds hs)
  have hgood : ∀ᶠ X in 𝓝 (exteriorComplexTortoise ρ), X∈e.target ∧ g X-1∈Complex.slitPlane := by
    filter_upwards [e.open_target.mem_nhds hx,hslit] with X hX hXs
    exact ⟨hX,hXs⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨r,g,hr,?_,hg0,?_⟩
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro X hX
    have hXg := hball hX
    have hright : exteriorComplexTortoise (g X)=X := e.right_inv hXg.1
    have hleft : ∀ᶠ u in 𝓝 (g X), g (exteriorComplexTortoise u)=u := by
      filter_upwards [e.open_source.mem_nhds (e.map_target hXg.1)] with u hu
      exact e.left_inv hu
    have hd := (exterior_tortoise_strict_derivative (g X) hXg.2).to_local_left_inverse
      (horizon_exterior_tortoise_derivative_ne_zero hXg.2) hleft
    rw [hright] at hd
    exact hd.hasDerivAt.differentiableAt.differentiableWithinAt
  · intro X hX
    exact ⟨(hball hX).2,e.right_inv (hball hX).1⟩

end RWZ
