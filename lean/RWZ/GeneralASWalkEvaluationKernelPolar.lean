import RWZ.GeneralASWalkEvaluationKernelParity

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def waeZUp (ell : ℕ) (X : ℝ) : ℂ :=
  ((multipoleL ell-2:ℝ):ℂ)/(specialXi (multipoleL ell) X:ℂ)

theorem wae_zup_inverse (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    waeZUp ell X=(((multipoleL ell-2)/(multipoleL ell+1):ℝ):ℂ)*specialInverseXi (multipoleL ell) X := by
  have hp : ((multipoleL ell+1:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  dsimp [waeZUp,specialInverseXi]
  push_cast
  push_cast at hp
  field_simp [hp]
  <;> ring

theorem wae_zup_derivative (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    HasDerivAt (waeZUp ell) (physicalDarbouxU (multipoleL ell) X*waeZUp ell X) X := by
  have he := funext (wae_zup_inverse ell hell)
  rw [he]
  convert (special_inverse_xi_derivative (multipole_L_bound ell hell) X).const_mul
    (((multipoleL ell-2)/(multipoleL ell+1):ℝ):ℂ) using 1 <;> ring

theorem wae_zup_equation (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    HasDerivAt (deriv (waeZUp ell))
      (((waeAS ell)^2+(physicalPotential .polar ell X:ℂ))*waeZUp ell X) X := by
  have he := funext (wae_zup_inverse ell hell)
  have hd : deriv (waeZUp ell)=fun Y => (((multipoleL ell-2)/(multipoleL ell+1):ℝ):ℂ)*
      deriv (specialInverseXi (multipoleL ell)) Y := by
    funext Y
    rw [he]
    exact ((special_inverse_xi_derivative (multipole_L_bound ell hell) Y).differentiableAt.hasDerivAt.const_mul _).deriv
  rw [hd]
  have hh := (special_inverse_xi_equation (multipole_L_bound ell hell) X).const_mul
    (((multipoleL ell-2)/(multipoleL ell+1):ℝ):ℂ)
  convert hh using 1
  rw [wae_zup_inverse ell hell X]
  dsimp [waeAS,physicalPotential]
  ring

theorem wae_DU (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    deriv (asOutgoingReal ell) X+physicalDarbouxU (multipoleL ell) X*asOutgoingReal ell X=
      (removableASIndex ell:ℂ)*waeZUp ell X := by
  rw [(as_outgoing_real_derivative ell hell X).deriv,asOutgoingReal,
    (ch_phi_derivative (multipole_L_bound ell hell) X).deriv,
    (ch_psi_derivative (multipole_L_bound ell hell) X).deriv]
  have hx : (specialXi (multipoleL ell) X:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) X).ne'
  have hp : (multipoleL ell:ℂ)+1≠0 := by exact_mod_cast (show multipoleL ell+1≠0 by have := multipole_L_bound ell hell; linarith)
  have hpr : (1:ℂ)+(multipoleL ell:ℂ)≠0 := by simpa only [add_comm] using hp
  dsimp [chPhi,chDensity,waeZUp]
  push_cast
  field_simp [hx,hp,hpr]
  <;> ring

theorem wae_DF (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X+
      physicalDarbouxU (multipoleL ell) X*chFiniteField (multipoleL ell) (removableASIndex ell) X=
      (ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*(specialXi (multipoleL ell) X:ℂ)) := by
  rw [ghc_actual_in_derivative ell hell X,ghc_actual_in_basis ell hell X,
    (ch_phi_derivative (multipole_L_bound ell hell) X).deriv,
    (ch_psi_derivative (multipole_L_bound ell hell) X).deriv]
  have hx : (specialXi (multipoleL ell) X:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) X).ne'
  have hp : (multipoleL ell:ℂ)+1≠0 := by exact_mod_cast (show multipoleL ell+1≠0 by have := multipole_L_bound ell hell; linarith)
  have hpr : (1:ℂ)+(multipoleL ell:ℂ)≠0 := by simpa only [add_comm] using hp
  dsimp [chPhi,chDensity]
  push_cast
  field_simp [hx,hp,hpr]
  <;> ring

theorem wae_zup_anchor (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    (ContinuedUP.value .polar ell σ (waeAS ell) 1,ContinuedUP.first .polar ell σ (waeAS ell) 1)=
      (waeZUp ell 1,physicalDarbouxU (multipoleL ell) 1*waeZUp ell 1) := by
  have hp := wae_up_parity_anchor ell hell hσ (wae_as_nonzero ell hell)
    (by rw [wae_as_damping ell hell hσ])
  have hr := as_outgoing_actual_global_state ell hell hσ 1
  change ContinuedUP.state .axial ell σ (waeAS ell) 1=_ at hr
  rw [show ContinuedUP.value .axial ell σ (waeAS ell) 1=asOutgoingReal ell 1 from congrArg Prod.fst hr,
    show ContinuedUP.first .axial ell σ (waeAS ell) 1=deriv (asOutgoingReal ell) 1 from congrArg Prod.snd hr] at hp
  have hn : (removableASIndex ell:ℂ)≠0 := by exact_mod_cast (removable_as_index_positive ell hell).ne'
  have hscalar : (darbouxGamma (multipoleL ell):ℂ)-waeAS ell=(removableASIndex ell:ℂ) := by
    have h := removable_as_index_frequency ell
    have hc : (removableASIndex ell:ℂ)=2*(darbouxGamma (multipoleL ell):ℂ) := by exact_mod_cast h
    rw [waeAS,hc]
    ring
  rw [hscalar] at hp
  have h0 : ContinuedUP.value .polar ell σ (waeAS ell) 1=waeZUp ell 1 := by
    apply mul_left_cancel₀ hn
    rw [hp.1,wae_DU ell hell 1]
  apply Prod.ext h0
  apply mul_left_cancel₀ hn
  have he : (physicalDarbouxU (multipoleL ell) 1^2-(darbouxGamma (multipoleL ell):ℂ)^2+(waeAS ell)^2)*
      asOutgoingReal ell 1+physicalDarbouxU (multipoleL ell) 1*deriv (asOutgoingReal ell) 1=
      physicalDarbouxU (multipoleL ell) 1*(deriv (asOutgoingReal ell) 1+
        physicalDarbouxU (multipoleL ell) 1*asOutgoingReal ell 1) := by dsimp [waeAS]; ring
  rw [he,wae_DU ell hell 1] at hp
  linear_combination hp.2

/-- Actual closed polar UP state, both rows and all finite real X. -/
theorem wae_zup_global (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.state .polar ell σ (waeAS ell) X=
      (waeZUp ell X,physicalDarbouxU (multipoleL ell) X*waeZUp ell X) := by
  have hseed := wae_zup_anchor ell hell hσ
  rw [←(wae_zup_derivative ell hell 1).deriv] at hseed
  change ContinuedUP.state .polar ell σ (waeAS ell) 1=_ at hseed
  have hraw := (ContinuedUP.state_initial .polar ell σ (waeAS ell)).symm.trans hseed
  change physicalRadialPropagator (physicalPotential .polar ell) (waeAS ell) 1 X _=_
  rw [hraw]
  have he := physical_radial_propagator_reproduces
    ((physical_potential_properties .polar ell hell).1) (waeAS ell) 1
    (fun Y => (wae_zup_derivative ell hell Y).differentiableAt.hasDerivAt)
    (wae_zup_equation ell hell) X
  simpa only [(wae_zup_derivative ell hell X).deriv] using he

theorem wae_polar_up_limit (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun s => ContinuedUP.value .polar ell σ s X)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (waeZUp ell X)) := by
  have h := ContinuedUP.state_strict_boundary_limit .polar ell hell hσ (wae_as_nonzero ell hell)
    (by rw [wae_as_damping ell hell hσ]) X
  rw [wae_zup_global ell hell hσ X] at h
  exact (continuous_fst.tendsto _).comp h

theorem wae_polar_incoming_residue (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun s => (s-waeAS ell)*(ContinuedUP.incoming .polar ell hell s).value X)
      (𝓝[rayDampingDomain σ] (waeAS ell))
      (𝓝 ((ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*(specialXi (multipoleL ell) X:ℂ)))) := by
  have hh := (wae_rw_incoming_state_limit ell hell X).mono_left (wae_bank_le_punctured ell σ)
  have ht := ((continuous_snd.tendsto _).comp hh).add
    (((continuous_fst.tendsto _).comp hh).const_mul (physicalDarbouxU (multipoleL ell) X))
  rw [wae_DF ell hell X] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (wae_incoming_parity ell hell hσ X hs).symm.trans (by dsimp [waeAS]; ring)

end RWZ
