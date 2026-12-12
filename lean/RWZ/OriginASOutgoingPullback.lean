import RWZ.OriginASOutgoingExterior
import RWZ.OriginASOutgoingState

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual radial-Log chart on which the frozen exterior inverse applies. -/
theorem origin_as_outgoing_chart_neighborhood {ρ : ℂ}
    (hs : ρ-1∈Complex.slitPlane) (hX : 0<(exteriorComplexTortoise ρ).re) :
    ∀ᶠ z in 𝓝 ρ, z-1∈Complex.slitPlane ∧ 0<(exteriorComplexTortoise z).re := by
  have hsl := (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).mem_nhds hs
  have hr := (Complex.continuous_re.continuousAt.comp
    (exterior_tortoise_strict_derivative ρ hs).continuousAt).tendsto.eventually (eventually_gt_nhds hX)
  filter_upwards [hsl,hr] with z hsz hrz
  exact ⟨hsz,hrz⟩

theorem origin_as_outgoing_chart_value (ell : ℕ) (hell : 2≤ell) {ρ : ℂ}
    (hs : ρ-1∈Complex.slitPlane) (hX : 0<(exteriorComplexTortoise ρ).re) :
    originASOutgoingRadial ell ρ=asOutgoingU ell (exteriorComplexTortoise ρ) := by
  have he := origin_as_outgoing_exterior_value ell hell hX
  rw [←exterior_complex_unique (exteriorComplexTortoise ρ) ρ hX hs rfl] at he
  exact he

theorem origin_as_outgoing_chart_xrow (ell : ℕ) (hell : 2≤ell) {ρ : ℂ}
    (hs : ρ-1∈Complex.slitPlane) (hX : 0<(exteriorComplexTortoise ρ).re) :
    originASOutgoingXRow ell ρ=asOutgoingUPrime ell (exteriorComplexTortoise ρ) := by
  have h0 := exterior_slit_rho_ne_zero hs
  have ht := Complex.slitPlane_ne_zero hs
  have hd := (as_outgoing_u_derivative ell hX).comp ρ
    (exterior_tortoise_strict_derivative ρ hs).hasDerivAt
  have he : originASOutgoingRadial ell =ᶠ[𝓝 ρ]
      (fun z => asOutgoingU ell (exteriorComplexTortoise z)) := by
    filter_upwards [origin_as_outgoing_chart_neighborhood hs hX] with z hz
    exact origin_as_outgoing_chart_value ell hell hz.1 hz.2
  rw [originASOutgoingXRow,(hd.congr_of_eventuallyEq he).deriv]
  field_simp [h0,ht]
  ring

/-- Actual RW radial equation on the exterior chart, derived from BOTH
actual selected-UP state rows. The radial equation is not an input. -/
theorem origin_as_outgoing_chart_equation (ell : ℕ) (hell : 2≤ell) {ρ : ℂ}
    (hs : ρ-1∈Complex.slitPlane) (hX : 0<(exteriorComplexTortoise ρ).re) :
    (ρ-1)/ρ*deriv (originASOutgoingXRow ell) ρ=
      ((darbouxGamma (multipoleL ell):ℂ)^2+complexRWPotential (multipoleL ell) ρ)*
        originASOutgoingRadial ell ρ := by
  have h0 := exterior_slit_rho_ne_zero hs
  have ht := Complex.slitPlane_ne_zero hs
  have hd := (as_outgoing_actual_equation ell hell hX).comp ρ
    (exterior_tortoise_strict_derivative ρ hs).hasDerivAt
  have he : originASOutgoingXRow ell =ᶠ[𝓝 ρ]
      (fun z => asOutgoingUPrime ell (exteriorComplexTortoise z)) := by
    filter_upwards [origin_as_outgoing_chart_neighborhood hs hX] with z hz
    exact origin_as_outgoing_chart_xrow ell hell hz.1 hz.2
  rw [(hd.congr_of_eventuallyEq he).deriv]
  rw [←origin_as_outgoing_chart_value ell hell hs hX]
  have hV : exteriorPotential .axial ell (exteriorComplexTortoise ρ)=
      complexRWPotential (multipoleL ell) ρ := by
    unfold exteriorPotential exteriorRadialQ
    rw [exterior_analytic_rho_right _ hX,
      ←exterior_complex_unique (exteriorComplexTortoise ρ) ρ hX hs rfl]
  rw [hV]
  field_simp [h0,ht]
  ring

end RWZ
