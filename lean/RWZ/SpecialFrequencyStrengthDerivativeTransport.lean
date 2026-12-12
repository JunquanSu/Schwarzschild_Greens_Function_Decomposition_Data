import RWZ.SpecialFrequencyStrengthDerivativeDensity

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

/-- The parameter derivative of the propagator cancels between banks
because their zeroth-order actual AS seeds agree. Thus their difference
propagates homogeneously, without assuming interchange of endpoint limits. -/
theorem strength_derivative_jet_transport (X : ℝ) :
    strengthDerivativeJet 1 X-strengthDerivativeJet (-1) X =
      physicalRadialPropagator (physicalPotential .axial 2) (-4) 1 X
        (strengthDerivativeJet 1 1-strengthDerivativeJet (-1) 1) := by
  let P := fun s => physicalRadialPropagator (physicalPotential .axial 2) s 1 X
  have hP := (physical_radial_propagator_entire (physical_potential_properties .axial 2 (by norm_num)).1 1 X (-4)).hasDerivAt
  have hi (σ : ℝ) : bankDerivativeSeed .axial 2 σ =
      (fun s => bankDerivativeUPState .axial 2 σ s 1) := by
    funext s
    simp [bankDerivativeUPState,physical_radial_propagator_initial]
  have hd (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      strengthDerivativeJet σ X = deriv P (-4) (bankDerivativeSeed .axial 2 σ (-4))+
        P (-4) (strengthDerivativeJet σ 1) := by
    have hS := (bank_derivative_seed_disk .axial 2 (by norm_num) hσ (-4) (by simp)).differentiableAt.hasDerivAt
    have hh := (hP.clm_apply hS).deriv
    change deriv (fun s => P s (bankDerivativeSeed .axial 2 σ s)) (-4) = _ at hh
    have hhf : (fun s => P s (bankDerivativeSeed .axial 2 σ s)) =
        (fun s => bankDerivativeUPState .axial 2 σ s X) := rfl
    rw [hhf,hi σ] at hh
    rw [←hi σ] at hh
    rw [show deriv (bankDerivativeSeed .axial 2 σ) (-4) = strengthDerivativeJet σ 1 by rw [hi σ]; rfl] at hh
    exact hh
  have he : bankDerivativeSeed .axial 2 1 (-4)=bankDerivativeSeed .axial 2 (-1) (-4) := by
    rw [hi 1,hi (-1)]
    dsimp only
    rw [bank_derivative_UP_at_AS .axial 2 (by norm_num) (Or.inl rfl),
      bank_derivative_UP_at_AS .axial 2 (by norm_num) (Or.inr rfl),
      co_actual_global_state (Or.inl rfl),co_actual_global_state (Or.inr rfl)]
  rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl),he,map_sub]
  abel

theorem strength_derivative_xi_propagation (X : ℝ) :
    physicalRadialPropagator (physicalPotential .axial 2) (-4) 1 X
      ((specialXi 6 1:ℂ),((deriv (specialXi 6) 1:ℝ):ℂ)) =
      ((specialXi 6 X:ℂ),((deriv (specialXi 6) X:ℝ):ℂ)) := by
  let f : ℝ → ℂ := fun Y => (specialXi 6 Y:ℂ)
  have he : deriv f = fun Y => ((deriv (specialXi 6) Y:ℝ):ℂ) := by
    funext Y
    change deriv (fun T:ℝ => (specialXi 6 T:ℂ)) Y = _
    rw [((special_xi_derivative (by norm_num : (6:ℝ) ≤ 6) Y).ofReal_comp).deriv,
      (special_xi_derivative (by norm_num : (6:ℝ) ≤ 6) Y).deriv]
  have hf (Y : ℝ) : HasDerivAt f (deriv f Y) Y := by
    rw [he]
    exact ((special_xi_derivative (by norm_num : (6:ℝ) ≤ 6) Y).differentiableAt.hasDerivAt).ofReal_comp
  have hff (Y : ℝ) : HasDerivAt (deriv f)
      (((-4:ℂ)^2+(physicalPotential .axial 2 Y:ℂ))*f Y) Y := by
    rw [he]
    have hh := (special_xi_equation (by norm_num : (6:ℝ) ≤ 6) Y).ofReal_comp
    norm_num [darbouxGamma] at hh
    norm_num [physicalPotential,multipoleL,f]
    simpa only [add_comm] using hh
  simpa only [he] using physical_radial_propagator_reproduces
    (physical_potential_properties .axial 2 (by norm_num)).1 (-4) 1 hf hff X

/-- Both actual jet rows at EVERY finite real X. The derivative is
still the proved actual real-cut derivative, with no nonzero premise. -/
theorem strength_derivative_bank_xi_global (X : ℝ) :
    strengthDerivativeJet 1 X-strengthDerivativeJet (-1) X =
      (-Complex.I*(strengthDerivativeActual:ℂ)/4) •
        ((specialXi 6 X:ℂ),((deriv (specialXi 6) X:ℝ):ℂ)) := by
  rw [strength_derivative_jet_transport,strength_derivative_bank_xi (by norm_num : (0:ℝ)<1),
    map_smul,strength_derivative_xi_propagation]

end RWZ
