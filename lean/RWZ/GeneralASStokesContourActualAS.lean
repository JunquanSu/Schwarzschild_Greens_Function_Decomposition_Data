import RWZ.GeneralASStokesContourTube

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1800000

noncomputable def gascAS (ell:ℕ) (X:ℂ) : ℂ :=
  Complex.exp ((gascGamma ell:ℂ)*X)*asOutgoingR (multipoleL ell-2) (removableASIndex ell)
    (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹
noncomputable def gascASPrime (ell:ℕ) (X:ℂ) : ℂ :=
  Complex.exp ((gascGamma ell:ℂ)*X)*((gascGamma ell:ℂ)*
    asOutgoingR (multipoleL ell-2) (removableASIndex ell) (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹+
    asOutgoingS (multipoleL ell-2) (removableASIndex ell) (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹)
noncomputable def gascASSecond (ell:ℕ) (X:ℂ) : ℂ :=
  Complex.exp ((gascGamma ell:ℂ)*X)*((gascGamma ell:ℂ)^2*
    asOutgoingR (multipoleL ell-2) (removableASIndex ell) (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹+
    2*(gascGamma ell:ℂ)*asOutgoingS (multipoleL ell-2) (removableASIndex ell)
      (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹+
    asOutgoingT (multipoleL ell-2) (removableASIndex ell) (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹)

theorem gasc_AS_derivative (ell:ℕ) {X:ℂ} (hX:X∈exteriorAnalyticDomain) :
    HasDerivAt (gascAS ell) (gascASPrime ell X) X := by
  have hi := strength_contour_inverse_rows hX
  have hr := as_outgoing_envelope_derivative (multipoleL ell-2) (removableASIndex ell) hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (gascGamma ell:ℂ)).cexp
  convert he.mul hr using 1
  dsimp [gascASPrime]
  ring

theorem gasc_AS_prime_source (ell:ℕ) {X:ℂ} (hX:X∈exteriorAnalyticDomain) :
    HasDerivAt (gascASPrime ell) (gascASSecond ell X) X := by
  have hi := strength_contour_inverse_rows hX
  have hr := as_outgoing_envelope_derivative (multipoleL ell-2) (removableASIndex ell) hi.1 hi.2 rfl rfl
  have hs := as_outgoing_envelope_second (multipoleL ell-2) (removableASIndex ell) hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (gascGamma ell:ℂ)).cexp
  convert he.mul ((hr.const_mul (gascGamma ell:ℂ)).add hs) using 1
  dsimp [gascASSecond]
  ring

theorem gasc_AS_right (ell:ℕ) {X:ℂ} (hX:0<X.re) :
    gascAS ell X=asOutgoingU ell X ∧ gascASPrime ell X=asOutgoingUPrime ell X := by
  simp [gascAS,gascASPrime,gascGamma,asOutgoingU,asOutgoingUPrime,exterior_analytic_rho_right X hX]

theorem gasc_AS_second_right (ell:ℕ) (hell:2≤ell) {X:ℂ} (hX:0<X.re) :
    gascASSecond ell X=((waeAS ell)^2+exteriorPotential .axial ell X)*gascAS ell X := by
  have he : gascASPrime ell=ᶠ[𝓝 X] asOutgoingUPrime ell := by
    filter_upwards [exterior_right_halfplane_open.mem_nhds hX] with Y hY
    exact (gasc_AS_right ell hY).2
  have hh := (gasc_AS_prime_source ell (Or.inl hX)).unique
    ((as_outgoing_actual_equation ell hell hX).congr_of_eventuallyEq he)
  rw [(gasc_AS_right ell hX).1]
  convert hh using 1 <;> dsimp [waeAS,gascGamma] <;> ring

/-- The actual AS ODE on both tubes follows by spatial analytic
continuation from the proved actual right-half-plane equation. -/
theorem gasc_AS_prime_equation (ell:ℕ) (hell:2≤ell) {σ:ℝ}
    (hσ:σ=1 ∨ σ=-1) {X:ℂ} (hX:X∈gascTube σ) :
    HasDerivAt (gascASPrime ell)
      (((waeAS ell)^2+exteriorPotential .axial ell X)*gascAS ell X) X := by
  have hf : AnalyticOnNhd ℂ (gascASSecond ell) (gascTube σ) := by
    apply DifferentiableOn.analyticOnNhd _ (gasc_tube_open σ)
    intro Y hY
    have hi := strength_contour_inverse_rows (gasc_tube_domain hσ hY)
    have hu := hi.1.differentiableAt
    have hv := hi.2.differentiableAt
    have hb := (asOutgoingB (multipoleL ell-2) (removableASIndex ell)).differentiable
    have hb1 := (asOutgoingB (multipoleL ell-2) (removableASIndex ell)).derivative.differentiable
    have hb2 := (asOutgoingB (multipoleL ell-2) (removableASIndex ell)).derivative.derivative.differentiable
    apply DifferentiableAt.differentiableWithinAt
    unfold gascASSecond asOutgoingR asOutgoingS asOutgoingT
    fun_prop
  have hU : AnalyticOnNhd ℂ (gascAS ell) exteriorAnalyticDomain :=
    DifferentiableOn.analyticOnNhd (fun Y hY =>
      (gasc_AS_derivative ell hY).differentiableAt.differentiableWithinAt) exterior_analytic_domain_open
  have hg : AnalyticOnNhd ℂ (fun Y => ((waeAS ell)^2+exteriorPotential .axial ell Y)*gascAS ell Y)
      (gascTube σ) := by
    intro Y hY
    exact (analyticAt_const.add (exterior_potential_analytic .axial ell hell Y (gasc_tube_domain hσ hY))).mul
      (hU Y (gasc_tube_domain hσ hY))
  have hh := gasc_tube_identity hσ hf hg (fun Y hY => gasc_AS_second_right ell hell hY) hX
  rw [←hh]
  exact gasc_AS_prime_source ell (gasc_tube_domain hσ hX)

end RWZ
