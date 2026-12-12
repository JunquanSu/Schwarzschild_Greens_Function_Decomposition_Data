import RWZ.GeneralASOutgoingBanks

namespace RWZ
open Filter Set ExteriorJost
open scoped Topology

theorem as_outgoing_real_first (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    asOutgoingUPrime ell (x:ℂ)=deriv (asOutgoingReal ell) x := by
  have he : (fun y : ℝ => asOutgoingU ell (y:ℂ))=asOutgoingReal ell :=
    funext (as_outgoing_real_reduction ell hell)
  have hd := (as_outgoing_u_derivative ell hx).comp_ofReal
  rw [he] at hd
  exact hd.deriv.symm

theorem as_outgoing_actual_spatial_state (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {X : ℂ} (hX : 0<X.re) :
    (spatialJost .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ)) X,
      deriv (spatialJost .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ))) X)=
        (asOutgoingU ell X,asOutgoingUPrime ell X) := by
  have hg : (darbouxGamma (multipoleL ell):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_gamma_positive (multipole_L_bound ell hell)).ne'
  have h := as_outgoing_actual_vertical_state ell hell hX hσ (σ*X.im)
  rw [spatial_ray_representation X hσ] at h
  rw [←spatial_jost_ray,spatial_ray_representation X hσ] at h
  have hd := (spatial_jost_derivative_ray .axial ell hell hX hσ (neg_ne_zero.mpr hg)
    (by rw [(as_outgoing_as_damping ell hell hσ).1]) (σ*X.im)).deriv
  rw [spatial_ray_representation X hσ] at hd
  exact Prod.ext (congrArg Prod.fst h).symm (hd.trans (congrArg Prod.snd h).symm)

/-- Same actual UP seed, then the existing physical finite-interval IVP.
No new continued field or growing-axis boundary condition is defined. -/
theorem as_outgoing_actual_global_state (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.state .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ)) X=
      (asOutgoingReal ell X,deriv (asOutgoingReal ell) X) := by
  have hs := as_outgoing_actual_vertical_state ell hell (by norm_num : (0:ℝ)<1) hσ 0
  have hp : exteriorRayPoint 1 0 σ 0=(1:ℂ) := by simp [exteriorRayPoint]
  rw [hp] at hs
  have hseed : (outgoingJost .axial ell 1 σ (-(darbouxGamma (multipoleL ell):ℂ)) 0,
      outgoingPrime .axial ell 1 σ (-(darbouxGamma (multipoleL ell):ℂ)) 0)=
      (asOutgoingReal ell 1,deriv (asOutgoingReal ell) 1) := by
    rw [←hs]
    exact Prod.ext (by simpa using as_outgoing_real_reduction ell hell 1)
      (by simpa using as_outgoing_real_first ell hell (x := 1) (by norm_num))
  change physicalRadialPropagator (physicalPotential .axial ell)
    (-(darbouxGamma (multipoleL ell):ℂ)) 1 X _=_
  rw [hseed]
  exact physical_radial_propagator_reproduces (physical_rw_continuous _) _ 1
    (fun Y => (as_outgoing_real_derivative ell hell Y).differentiableAt.hasDerivAt)
    (fun Y => by simpa only [neg_sq,physicalPotential] using as_outgoing_real_equation ell hell Y) X

noncomputable def asOutgoingCO (ell : ℕ) : ℝ :=
  1/asOmega (multipoleL ell) (removableASIndex ell) 1

theorem as_outgoing_co_negative (ell : ℕ) (hell : 2≤ell) : asOutgoingCO ell<0 :=
  div_neg_of_pos_of_neg (by norm_num) (as_integer_ell_omega_one_negative ell hell)

theorem as_outgoing_co_nonzero (ell : ℕ) (hell : 2≤ell) : asOutgoingCO ell≠0 :=
  (as_outgoing_co_negative ell hell).ne

theorem as_outgoing_co_explicit (ell : ℕ) (hell : 2≤ell) :
    asOutgoingCO ell= -((removableASIndex ell:ℝ)^removableASIndex ell*
        (multipoleL ell-2)^2*(multipoleL ell+1))/
      (3*((removableASIndex ell-1).factorial:ℝ)*Real.exp (removableASIndex ell:ℝ)) := by
  rw [asOutgoingCO,as_integer_ell_omega_one_explicit ell hell]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,one_mul]
  ring

theorem as_outgoing_real_selection (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    asOutgoingReal ell X=
      ((((removableASIndex ell:ℝ)*(multipoleL ell-2)/asOutgoingCO ell:ℝ):ℂ))*
        (specialXi (multipoleL ell) X:ℂ)*
          (1+(asOutgoingCO ell:ℂ)*(chIntegral (multipoleL ell) X:ℂ)) := by
  rw [←as_outgoing_real_reduction ell hell X,as_outgoing_field_real ell hell X,
    as_integer_ell_actual_quadrature ell hell X]
  have ho : (asOmega (multipoleL ell) (removableASIndex ell) 1:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (as_integer_ell_omega_one_nonzero ell hell)
  dsimp [asOutgoingCO]
  push_cast
  field_simp
  <;> ring

/-- General integer-ell ACTUAL normalized-UP coefficient. Both closed banks
are identified, not stipulated. C_O is the proved nonzero reciprocal. -/
theorem as_outgoing_actual_CO (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.value .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ)) X=
      ((((removableASIndex ell:ℝ)*(multipoleL ell-2)/asOutgoingCO ell:ℝ):ℂ))*
        (specialXi (multipoleL ell) X:ℂ)*
          (1+(asOutgoingCO ell:ℂ)*(chIntegral (multipoleL ell) X:ℂ)) := by
  exact (congrArg Prod.fst (as_outgoing_actual_global_state ell hell hσ X)).trans
    (as_outgoing_real_selection ell hell X)

theorem as_outgoing_actual_banks_equal (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    ContinuedUP.state .axial ell 1 (-(darbouxGamma (multipoleL ell):ℂ)) X=
      ContinuedUP.state .axial ell (-1) (-(darbouxGamma (multipoleL ell):ℂ)) X := by
  rw [as_outgoing_actual_global_state ell hell (Or.inl rfl),
    as_outgoing_actual_global_state ell hell (Or.inr rfl)]

theorem as_outgoing_actual_lateral_state (ell : ℕ) (hell : 2≤ell)
    {h σ : ℝ} (hh : 0<h) (hσ : σ=1 ∨ σ=-1) (t : ℝ) :
    Tendsto (fun n => (outgoingJost .axial ell h σ
      (strictApproach σ (-(darbouxGamma (multipoleL ell):ℂ)) n) t,
      outgoingPrime .axial ell h σ (strictApproach σ (-(darbouxGamma (multipoleL ell):ℂ)) n) t)) atTop
      (𝓝 (asOutgoingU ell (exteriorRayPoint h 0 σ t),asOutgoingUPrime ell (exteriorRayPoint h 0 σ t))) := by
  rw [as_outgoing_actual_vertical_state ell hell hh hσ t]
  have hg : (darbouxGamma (multipoleL ell):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_gamma_positive (multipole_L_bound ell hell)).ne'
  exact actual_state_approach_limit .axial ell hell hh hσ (neg_ne_zero.mpr hg)
    (by rw [(as_outgoing_as_damping ell hell hσ).1]) t

end RWZ
