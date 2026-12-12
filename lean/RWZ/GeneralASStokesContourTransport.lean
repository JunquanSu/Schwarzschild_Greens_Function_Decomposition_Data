import RWZ.GeneralASStokesContourNormalization

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1700000

theorem gasc_jet_transport (ell:ℕ) (hell:2≤ell) (X : ℝ) :
    gascUPJet ell 1 X-gascUPJet ell (-1) X =
      physicalRadialPropagator (physicalPotential .axial ell) (waeAS ell) 1 X
        (gascUPJet ell 1 1-gascUPJet ell (-1) 1) := by
  let P := fun s => physicalRadialPropagator (physicalPotential .axial ell) s 1 X
  have hP := (physical_radial_propagator_entire (physical_potential_properties .axial ell hell).1 1 X (waeAS ell)).hasDerivAt
  have hi (σ : ℝ) : bankDerivativeSeed .axial ell σ =
      (fun s => bankDerivativeUPState .axial ell σ s 1) := by
    funext s
    simp [bankDerivativeUPState,physical_radial_propagator_initial]
  have hd (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      gascUPJet ell σ X = deriv P (waeAS ell) (bankDerivativeSeed .axial ell σ (waeAS ell))+
        P (waeAS ell) (gascUPJet ell σ 1) := by
    have hS := (bank_derivative_seed_analytic .axial ell hell hσ (waeAS ell) (wae_tilt_AS_domain ell hell σ)).differentiableAt.hasDerivAt
    have hh := (hP.clm_apply hS).deriv
    change deriv (fun s => P s (bankDerivativeSeed .axial ell σ s)) (waeAS ell) = _ at hh
    have hhf : (fun s => P s (bankDerivativeSeed .axial ell σ s)) =
        (fun s => bankDerivativeUPState .axial ell σ s X) := rfl
    rw [hhf,hi σ] at hh
    rw [←hi σ] at hh
    rw [show deriv (bankDerivativeSeed .axial ell σ) (waeAS ell) = gascUPJet ell σ 1 by rw [hi σ]; rfl] at hh
    exact hh
  have he : bankDerivativeSeed .axial ell 1 (waeAS ell)=bankDerivativeSeed .axial ell (-1) (waeAS ell) := by
    rw [hi 1,hi (-1)]
    dsimp only
    rw [wae_up_germ_at_AS .axial ell hell (Or.inl rfl),
      wae_up_germ_at_AS .axial ell hell (Or.inr rfl),waeAS,
      as_outgoing_actual_global_state ell hell (Or.inl rfl),as_outgoing_actual_global_state ell hell (Or.inr rfl)]
  rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl),he,map_sub]
  abel

theorem gasc_xi_propagation (ell:ℕ) (hell:2≤ell) (X:ℝ) :
    physicalRadialPropagator (physicalPotential .axial ell) (waeAS ell) 1 X
      ((specialXi (multipoleL ell) 1:ℂ),((deriv (specialXi (multipoleL ell)) 1:ℝ):ℂ)) =
      ((specialXi (multipoleL ell) X:ℂ),((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)) := by
  let f : ℝ→ℂ := fun Y => (specialXi (multipoleL ell) Y:ℂ)
  have he : deriv f=fun Y => ((deriv (specialXi (multipoleL ell)) Y:ℝ):ℂ) := by
    funext Y
    change deriv (fun T:ℝ => (specialXi (multipoleL ell) T:ℂ)) Y= _
    rw [((special_xi_derivative (multipole_L_bound ell hell) Y).ofReal_comp).deriv,
      (special_xi_derivative (multipole_L_bound ell hell) Y).deriv]
  have hf (Y:ℝ) : HasDerivAt f (deriv f Y) Y := by
    rw [he]
    exact ((special_xi_derivative (multipole_L_bound ell hell) Y).differentiableAt.hasDerivAt).ofReal_comp
  have hff (Y:ℝ) : HasDerivAt (deriv f)
      (((waeAS ell)^2+(physicalPotential .axial ell Y:ℂ))*f Y) Y := by
    rw [he]
    have hh := (special_xi_equation (multipole_L_bound ell hell) Y).ofReal_comp
    convert hh using 1
    dsimp [f,waeAS,physicalPotential]
    push_cast
    ring
  simpa only [he] using physical_radial_propagator_reproduces
    (physical_potential_properties .axial ell hell).1 (waeAS ell) 1 hf hff X

theorem gasc_bank_xi_global (ell:ℕ) (hell:2≤ell) (X:ℝ) :
    gascUPJet ell 1 X-gascUPJet ell (-1) X=
      (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ)) •
        ((specialXi (multipoleL ell) X:ℂ),((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)) := by
  rw [gasc_jet_transport ell hell,gasc_bank_xi ell hell (by norm_num : (0:ℝ)<1),
    map_smul,gasc_xi_propagation ell hell]

end RWZ
