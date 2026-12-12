import RWZ.GeneralASStokesContourBanks

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1700000

noncomputable def gascPolarJet (ell:ℕ) (σ X:ℝ) : RadialState :=
  deriv (fun s => bankDerivativeUPState .polar ell σ s X) (waeAS ell)

theorem gasc_polar_strength_derivative (ell:ℕ) (hell:2≤ell) :
    HasDerivAt (niaStrengthReal .polar ell) 0 (gascGamma ell) := by
  have hr := ((hasDerivAt_const (gascGamma ell) (gascGamma ell)).sub (hasDerivAt_id (gascGamma ell))).div
    ((hasDerivAt_const (gascGamma ell) (gascGamma ell)).add (hasDerivAt_id (gascGamma ell)))
      (by simp only [id_eq]; nlinarith [gasc_gamma_positive ell hell])
  have hh := hr.mul (gasc_q_derivative ell hell)
  have he : niaStrengthReal .polar ell=ᶠ[𝓝 (gascGamma ell)]
      (fun ν => (gascGamma ell-ν)/(gascGamma ell+ν)*niaStrengthReal .axial ell ν) := by
    filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
    exact exterior_parity_nia_strength ell hell hν
  convert hh.congr_of_eventuallyEq he using 1 <;> simp [gasc_q_zero ell hell]

theorem gasc_polar_strength_zero (ell:ℕ) (hell:2≤ell) :
    niaStrengthReal .polar ell (gascGamma ell)=0 := exterior_parity_nia_AS_zero ell hell

theorem gasc_polar_jet_zero (ell:ℕ) (hell:2≤ell) {X : ℝ} (hX : 0<X) :
    (gascPolarJet ell 1 X).1-(gascPolarJet ell (-1) X).1 =
      0 ∧
    (gascPolarJet ell 1 X).2-(gascPolarJet ell (-1) X).2 =
      0 := by
  have hG (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :=
    (wae_up_germ_analytic .polar ell hell hσ X).differentiableAt.hasDerivAt
  have h0 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .polar ell σ s X).1)
        (gascPolarJet ell σ X).1 (waeAS ell) := by
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (waeAS ell) (hG σ hσ)
  have h1 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .polar ell σ s X).2)
        (gascPolarJet ell σ X).2 (waeAS ell) := by
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (waeAS ell) (hG σ hσ)
  have hp0 := ((h0 1 (Or.inl rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hm0 := ((h0 (-1) (Or.inr rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hp1 := ((h1 1 (Or.inl rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hm1 := ((h1 (-1) (Or.inr rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hq := (gasc_polar_strength_derivative ell hell).ofReal_comp.const_mul Complex.I
  have hq0 : Complex.I*(niaStrengthReal .polar ell (gascGamma ell):ℂ)=0 := by rw [gasc_polar_strength_zero ell hell]; simp
  have hc := gasc_positive_continuous .polar ell hell hX
  have ht0 := strength_derivative_zero_product hq hq0 hc.1
  have ht1 := strength_derivative_zero_product hq hq0 hc.2
  have he0 : (fun ν:ℝ => (bankDerivativeUPState .polar ell 1 (-(ν:ℂ)) X).1-
      (bankDerivativeUPState .polar ell (-1) (-(ν:ℂ)) X).1) =ᶠ[𝓝 (gascGamma ell)]
      (fun ν => Complex.I*(niaStrengthReal .polar ell ν:ℂ)*RightJost.value .polar ell 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
    rw [strength_derivative_real_state .polar ell hell (Or.inl rfl) hν hX,
      strength_derivative_real_state .polar ell hell (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .polar ell hell hν hX).1
  have he1 : (fun ν:ℝ => (bankDerivativeUPState .polar ell 1 (-(ν:ℂ)) X).2-
      (bankDerivativeUPState .polar ell (-1) (-(ν:ℂ)) X).2) =ᶠ[𝓝 (gascGamma ell)]
      (fun ν => Complex.I*(niaStrengthReal .polar ell ν:ℂ)*RightJost.first .polar ell 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
    rw [strength_derivative_real_state .polar ell hell (Or.inl rfl) hν hX,
      strength_derivative_real_state .polar ell hell (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .polar ell hell hν hX).2
  have hu0 := (hp0.sub hm0).unique (ht0.congr_of_eventuallyEq he0)
  have hu1 := (hp1.sub hm1).unique (ht1.congr_of_eventuallyEq he1)
  change (gascPolarJet ell 1 X).1*(-1)-(gascPolarJet ell (-1) X).1*(-1) = _ at hu0
  change (gascPolarJet ell 1 X).2*(-1)-(gascPolarJet ell (-1) X).2*(-1) = _ at hu1
  norm_num only [Complex.ofReal_zero, mul_zero, zero_mul] at hu0 hu1
  constructor
  · norm_num only [Complex.ofReal_ofNat] at hu0
    linear_combination -hu0
  · norm_num only [Complex.ofReal_ofNat] at hu1
    linear_combination -hu1


theorem gasc_polar_jet_transport (ell:ℕ) (hell:2≤ell) (X : ℝ) :
    gascPolarJet ell 1 X-gascPolarJet ell (-1) X =
      physicalRadialPropagator (physicalPotential .polar ell) (waeAS ell) 1 X
        (gascPolarJet ell 1 1-gascPolarJet ell (-1) 1) := by
  let P := fun s => physicalRadialPropagator (physicalPotential .polar ell) s 1 X
  have hP := (physical_radial_propagator_entire (physical_potential_properties .polar ell hell).1 1 X (waeAS ell)).hasDerivAt
  have hi (σ : ℝ) : bankDerivativeSeed .polar ell σ =
      (fun s => bankDerivativeUPState .polar ell σ s 1) := by
    funext s
    simp [bankDerivativeUPState,physical_radial_propagator_initial]
  have hd (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      gascPolarJet ell σ X = deriv P (waeAS ell) (bankDerivativeSeed .polar ell σ (waeAS ell))+
        P (waeAS ell) (gascPolarJet ell σ 1) := by
    have hS := (bank_derivative_seed_analytic .polar ell hell hσ (waeAS ell) (wae_tilt_AS_domain ell hell σ)).differentiableAt.hasDerivAt
    have hh := (hP.clm_apply hS).deriv
    change deriv (fun s => P s (bankDerivativeSeed .polar ell σ s)) (waeAS ell) = _ at hh
    have hhf : (fun s => P s (bankDerivativeSeed .polar ell σ s)) =
        (fun s => bankDerivativeUPState .polar ell σ s X) := rfl
    rw [hhf,hi σ] at hh
    rw [←hi σ] at hh
    rw [show deriv (bankDerivativeSeed .polar ell σ) (waeAS ell) = gascPolarJet ell σ 1 by rw [hi σ]; rfl] at hh
    exact hh
  have he : bankDerivativeSeed .polar ell 1 (waeAS ell)=bankDerivativeSeed .polar ell (-1) (waeAS ell) := by
    rw [hi 1,hi (-1)]
    dsimp only
    rw [wae_up_germ_at_AS .polar ell hell (Or.inl rfl),
      wae_up_germ_at_AS .polar ell hell (Or.inr rfl),
      wae_zup_global ell hell (Or.inl rfl),wae_zup_global ell hell (Or.inr rfl)]
  rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl),he,map_sub]
  abel

/-- Actual polar UP frequency jets coincide at EVERY finite real X.
The local cut law is propagated by the actual entire IVP, so no false
uniqueness of a growing real-infinity condition is used. -/
theorem gasc_polar_jets_equal (ell:ℕ) (hell:2≤ell) (X : ℝ) :
    gascPolarJet ell 1 X=gascPolarJet ell (-1) X := by
  have hh := gasc_polar_jet_transport ell hell X
  have h0 := gasc_polar_jet_zero ell hell (by norm_num : (0:ℝ)<1)
  have he : gascPolarJet ell 1 1-gascPolarJet ell (-1) 1=0 := by
    exact Prod.ext h0.1 h0.2
  rw [he,map_zero] at hh
  exact sub_eq_zero.mp hh


end RWZ
