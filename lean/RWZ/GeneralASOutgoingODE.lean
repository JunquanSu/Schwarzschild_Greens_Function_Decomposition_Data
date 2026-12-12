import RWZ.GeneralASOutgoingReal
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace RWZ
open Set Filter
open scoped Topology

theorem as_right_halfplane_identity {f g : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f exteriorRightHalfPlane)
    (hg : AnalyticOnNhd ℂ g exteriorRightHalfPlane)
    (he : ∀ x : ℝ, 0<x → f (x:ℂ)=g (x:ℂ)) {X : ℂ} (hX : 0<X.re) : f X=g X := by
  have hc : IsPreconnected exteriorRightHalfPlane :=
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  let q := fun n : ℕ => ((1+1/((n:ℝ)+1):ℝ):ℂ)
  have htR : Tendsto (fun n : ℕ => (1+1/((n:ℝ)+1):ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  have ht : Tendsto q atTop (𝓝 (1:ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp htR
  have hne : ∀ n, q n≠1 := by
    intro n hh
    have hr := congrArg Complex.re hh
    simp only [q,Complex.ofReal_re,Complex.one_re] at hr
    have hp : 0<1/((n:ℝ)+1) := by positivity
    linarith
  have htp : Tendsto q atTop (𝓝[≠] (1:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hne⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), f z=g z :=
    htp.frequently (Eventually.of_forall (fun n => he _ (by positivity))).frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hc (by norm_num [exteriorRightHalfPlane]) hfreq hX

theorem as_outgoing_residual_real (ell : ℕ) (hell : 2≤ell) (x : ℝ) (hx : 0<x) :
    asOutgoingUSecond ell (x:ℂ)=
      (((darbouxGamma (multipoleL ell):ℂ)^2+exteriorPotential .axial ell (x:ℂ))*asOutgoingU ell (x:ℂ)) := by
  have he : (fun y : ℝ => asOutgoingU ell (y:ℂ))=asOutgoingReal ell :=
    funext (as_outgoing_real_reduction ell hell)
  have hfirst (y : ℝ) (hy : 0<y) : deriv (asOutgoingReal ell) y=asOutgoingUPrime ell (y:ℂ) := by
    have hd := (as_outgoing_u_derivative ell hy).comp_ofReal
    rw [he] at hd
    exact hd.deriv
  have hd : HasDerivAt (deriv (asOutgoingReal ell)) (asOutgoingUSecond ell (x:ℂ)) x :=
    ((as_outgoing_u_prime_derivative ell hx).comp_ofReal).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact hfirst y hy)
  have hh := hd.unique (as_outgoing_real_equation ell hell x)
  rw [←as_outgoing_real_reduction ell hell x] at hh
  rw [exterior_potential_real .axial ell hell x hx]
  exact hh

theorem as_outgoing_field_analytic (ell : ℕ) (hell : 2≤ell) :
    AnalyticOnNhd ℂ (asOutgoingUSecond ell) exteriorRightHalfPlane ∧
    AnalyticOnNhd ℂ (fun X =>
      ((darbouxGamma (multipoleL ell):ℂ)^2+exteriorPotential .axial ell X)*asOutgoingU ell X)
        exteriorRightHalfPlane := by
  have hi (X : ℂ) (hX : X∈exteriorRightHalfPlane) := co_inverse_derivatives hX
  constructor
  · apply DifferentiableOn.analyticOnNhd _ exterior_right_halfplane_open
    intro X hX
    have hu := (hi X hX).1.differentiableAt
    have hv := (hi X hX).2.differentiableAt
    have hb := (asOutgoingB (multipoleL ell-2) (removableASIndex ell)).differentiable
    have hb1 := (asOutgoingB (multipoleL ell-2) (removableASIndex ell)).derivative.differentiable
    have hb2 := (asOutgoingB (multipoleL ell-2) (removableASIndex ell)).derivative.derivative.differentiable
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun Y => asOutgoingUSecond ell Y) X
    unfold asOutgoingUSecond asOutgoingR asOutgoingS asOutgoingT
    fun_prop
  · intro X hX
    exact (analyticAt_const.add (exterior_potential_analytic .axial ell hell X (Or.inl hX))).mul
      (((DifferentiableOn.analyticOnNhd (fun Y hY =>
        (as_outgoing_u_derivative ell hY).differentiableAt.differentiableWithinAt)
          exterior_right_halfplane_open) X hX))

/-- Actual complex ODE follows from the actual real quadrature and spatial
analytic identity. Neither equation nor UP matching is an input. -/
theorem as_outgoing_actual_equation (ell : ℕ) (hell : 2≤ell) {X : ℂ} (hX : 0<X.re) :
    HasDerivAt (asOutgoingUPrime ell)
      (((darbouxGamma (multipoleL ell):ℂ)^2+exteriorPotential .axial ell X)*asOutgoingU ell X) X := by
  have ha := as_outgoing_field_analytic ell hell
  have he := as_right_halfplane_identity ha.1 ha.2 (as_outgoing_residual_real ell hell) hX
  rw [←he]
  exact as_outgoing_u_prime_derivative ell hX

end RWZ
