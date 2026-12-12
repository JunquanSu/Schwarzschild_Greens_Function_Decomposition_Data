import RWZ.SpecialFrequencyStrengthContourStokes
import RWZ.ExteriorParityStrength

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

noncomputable def strengthContourPolarJet (σ X : ℝ) : RadialState :=
  deriv (fun s => bankDerivativeUPState .polar 2 σ s X) (-4)

/-- The ACTUAL polar cut has zero first derivative: both factors in
its proved parity strength law vanish. No double-zero premise is used. -/
theorem strength_contour_polar_strength_derivative :
    HasDerivAt (niaStrengthReal .polar 2) 0 4 := by
  have hr := ((hasDerivAt_const (4:ℝ) (4:ℝ)).sub (hasDerivAt_id (4:ℝ))).div
    ((hasDerivAt_const (4:ℝ) (4:ℝ)).add (hasDerivAt_id (4:ℝ))) (by norm_num)
  have hh := hr.mul strength_derivative_actual_exists
  have he : niaStrengthReal .polar 2 =ᶠ[𝓝 (4:ℝ)]
      (fun ν => (4-ν)/(4+ν)*niaStrengthReal .axial 2 ν) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
    have hp := exterior_parity_nia_strength 2 (by norm_num) hν
    norm_num [multipoleL,darbouxGamma] at hp
    exact hp
  convert hh.congr_of_eventuallyEq he using 1 <;>
    simp [strength_derivative_actual_zero]

theorem strength_contour_polar_strength_zero : niaStrengthReal .polar 2 4=0 := by
  have hp := exterior_parity_nia_AS_zero 2 (by norm_num)
  norm_num [multipoleL,darbouxGamma] at hp
  exact hp

theorem strength_contour_positive_continuous (p : Parity) {X : ℝ} (hX : 0<X) :
    ContinuousAt (fun ν:ℝ => RightJost.value p 2 1 (ν:ℂ) X) 4 ∧
    ContinuousAt (fun ν:ℝ => RightJost.first p 2 1 (ν:ℂ) X) 4 := by
  have hc := ExteriorJost.outgoing_closed_parameter_continuous p 2 (by norm_num)
    hX (Or.inl rfl) 0
  have hm : MapsTo (fun ν:ℝ => (ν:ℂ)) (Ioi 0) (ExteriorJost.closedRayDamping 1) := by
    simpa using RightJost.pia_real_parameter_maps 1 1 (by norm_num)
  have hv := hc.1.comp (by fun_prop : ContinuousOn (fun ν:ℝ => (ν:ℂ)) (Ioi 0)) hm
  have hp := hc.2.comp (by fun_prop : ContinuousOn (fun ν:ℝ => (ν:ℂ)) (Ioi 0)) hm
  constructor
  · apply ((hv.congr (fun ν _ => RightJost.value_eq_outgoing p 2 1 (ν:ℂ) X)).continuousAt
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<4)))
  · apply ((hp.congr (fun ν hν => RightJost.first_eq_outgoing p 2 (by norm_num)
      (Or.inl rfl) (hm hν).2 (hm hν).1 hX)).continuousAt
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<4)))

theorem strength_contour_polar_jet_zero {X : ℝ} (hX : 0<X) :
    (strengthContourPolarJet 1 X).1-(strengthContourPolarJet (-1) X).1 =
      0 ∧
    (strengthContourPolarJet 1 X).2-(strengthContourPolarJet (-1) X).2 =
      0 := by
  have hG (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :=
    (bank_derivative_UP_disk .polar 2 (by norm_num) hσ X (-4) (by simp)).differentiableAt.hasDerivAt
  have h0 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .polar 2 σ s X).1)
        (strengthContourPolarJet σ X).1 (-4) := by
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (-4) (hG σ hσ)
  have h1 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .polar 2 σ s X).2)
        (strengthContourPolarJet σ X).2 (-4) := by
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (-4) (hG σ hσ)
  have hp0 := ((h0 1 (Or.inl rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hm0 := ((h0 (-1) (Or.inr rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hp1 := ((h1 1 (Or.inl rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hm1 := ((h1 (-1) (Or.inr rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hq := strength_contour_polar_strength_derivative.ofReal_comp.const_mul Complex.I
  have hq0 : Complex.I*(niaStrengthReal .polar 2 4:ℂ)=0 := by rw [strength_contour_polar_strength_zero]; simp
  have hc := strength_contour_positive_continuous .polar hX
  have ht0 := strength_derivative_zero_product hq hq0 hc.1
  have ht1 := strength_derivative_zero_product hq hq0 hc.2
  have he0 : (fun ν:ℝ => (bankDerivativeUPState .polar 2 1 (-(ν:ℂ)) X).1-
      (bankDerivativeUPState .polar 2 (-1) (-(ν:ℂ)) X).1) =ᶠ[𝓝 4]
      (fun ν => Complex.I*(niaStrengthReal .polar 2 ν:ℂ)*RightJost.value .polar 2 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
    rw [strength_derivative_real_state .polar 2 (by norm_num) (Or.inl rfl) hν hX,
      strength_derivative_real_state .polar 2 (by norm_num) (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .polar 2 (by norm_num) hν hX).1
  have he1 : (fun ν:ℝ => (bankDerivativeUPState .polar 2 1 (-(ν:ℂ)) X).2-
      (bankDerivativeUPState .polar 2 (-1) (-(ν:ℂ)) X).2) =ᶠ[𝓝 4]
      (fun ν => Complex.I*(niaStrengthReal .polar 2 ν:ℂ)*RightJost.first .polar 2 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
    rw [strength_derivative_real_state .polar 2 (by norm_num) (Or.inl rfl) hν hX,
      strength_derivative_real_state .polar 2 (by norm_num) (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .polar 2 (by norm_num) hν hX).2
  have hu0 := (hp0.sub hm0).unique (ht0.congr_of_eventuallyEq he0)
  have hu1 := (hp1.sub hm1).unique (ht1.congr_of_eventuallyEq he1)
  change (strengthContourPolarJet 1 X).1*(-1)-(strengthContourPolarJet (-1) X).1*(-1) = _ at hu0
  change (strengthContourPolarJet 1 X).2*(-1)-(strengthContourPolarJet (-1) X).2*(-1) = _ at hu1
  norm_num only [Complex.ofReal_zero, mul_zero, zero_mul] at hu0 hu1
  constructor
  · norm_num only [Complex.ofReal_ofNat] at hu0
    linear_combination -hu0
  · norm_num only [Complex.ofReal_ofNat] at hu1
    linear_combination -hu1


theorem strength_contour_polar_jet_transport (X : ℝ) :
    strengthContourPolarJet 1 X-strengthContourPolarJet (-1) X =
      physicalRadialPropagator (physicalPotential .polar 2) (-4) 1 X
        (strengthContourPolarJet 1 1-strengthContourPolarJet (-1) 1) := by
  let P := fun s => physicalRadialPropagator (physicalPotential .polar 2) s 1 X
  have hP := (physical_radial_propagator_entire (physical_potential_properties .polar 2 (by norm_num)).1 1 X (-4)).hasDerivAt
  have hi (σ : ℝ) : bankDerivativeSeed .polar 2 σ =
      (fun s => bankDerivativeUPState .polar 2 σ s 1) := by
    funext s
    simp [bankDerivativeUPState,physical_radial_propagator_initial]
  have hd (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      strengthContourPolarJet σ X = deriv P (-4) (bankDerivativeSeed .polar 2 σ (-4))+
        P (-4) (strengthContourPolarJet σ 1) := by
    have hS := (bank_derivative_seed_disk .polar 2 (by norm_num) hσ (-4) (by simp)).differentiableAt.hasDerivAt
    have hh := (hP.clm_apply hS).deriv
    change deriv (fun s => P s (bankDerivativeSeed .polar 2 σ s)) (-4) = _ at hh
    have hhf : (fun s => P s (bankDerivativeSeed .polar 2 σ s)) =
        (fun s => bankDerivativeUPState .polar 2 σ s X) := rfl
    rw [hhf,hi σ] at hh
    rw [←hi σ] at hh
    rw [show deriv (bankDerivativeSeed .polar 2 σ) (-4) = strengthContourPolarJet σ 1 by rw [hi σ]; rfl] at hh
    exact hh
  have he : bankDerivativeSeed .polar 2 1 (-4)=bankDerivativeSeed .polar 2 (-1) (-4) := by
    rw [hi 1,hi (-1)]
    dsimp only
    rw [bank_derivative_UP_at_AS .polar 2 (by norm_num) (Or.inl rfl),
      bank_derivative_UP_at_AS .polar 2 (by norm_num) (Or.inr rfl),
      full_kernel_ZUp_global (Or.inl rfl),full_kernel_ZUp_global (Or.inr rfl)]
  rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl),he,map_sub]
  abel

/-- Actual polar UP frequency jets coincide at EVERY finite real X.
The local cut law is propagated by the actual entire IVP, so no false
uniqueness of a growing real-infinity condition is used. -/
theorem strength_contour_polar_jets_equal (X : ℝ) :
    strengthContourPolarJet 1 X=strengthContourPolarJet (-1) X := by
  have hh := strength_contour_polar_jet_transport X
  have h0 := strength_contour_polar_jet_zero (by norm_num : (0:ℝ)<1)
  have he : strengthContourPolarJet 1 1-strengthContourPolarJet (-1) 1=0 := by
    exact Prod.ext h0.1 h0.2
  rw [he,map_zero] at hh
  exact sub_eq_zero.mp hh

end RWZ
