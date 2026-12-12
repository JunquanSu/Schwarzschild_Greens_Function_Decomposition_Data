import RWZ.GeneralASStokesContourFrequency

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def gascUPJet (ell:ℕ) (σ X:ℝ) : RadialState :=
  deriv (fun s => bankDerivativeUPState .axial ell σ s X) (waeAS ell)

theorem gasc_positive_continuous (p:Parity) (ell:ℕ) (hell:2≤ell) {X : ℝ} (hX : 0<X) :
    ContinuousAt (fun ν:ℝ => RightJost.value p ell 1 (ν:ℂ) X) (gascGamma ell) ∧
    ContinuousAt (fun ν:ℝ => RightJost.first p ell 1 (ν:ℂ) X) (gascGamma ell) := by
  have hc := ExteriorJost.outgoing_closed_parameter_continuous p ell hell
    hX (Or.inl rfl) 0
  have hm : MapsTo (fun ν:ℝ => (ν:ℂ)) (Ioi 0) (ExteriorJost.closedRayDamping 1) := by
    simpa using RightJost.pia_real_parameter_maps 1 1 (by norm_num)
  have hv := hc.1.comp (by fun_prop : ContinuousOn (fun ν:ℝ => (ν:ℂ)) (Ioi 0)) hm
  have hp := hc.2.comp (by fun_prop : ContinuousOn (fun ν:ℝ => (ν:ℂ)) (Ioi 0)) hm
  constructor
  · apply ((hv.congr (fun ν _ => RightJost.value_eq_outgoing p ell 1 (ν:ℂ) X)).continuousAt
      (Ioi_mem_nhds (gasc_gamma_positive ell hell)))
  · apply ((hp.congr (fun ν hν => RightJost.first_eq_outgoing p ell hell
      (Or.inl rfl) (hm hν).2 (hm hν).1 hX)).continuousAt
      (Ioi_mem_nhds (gasc_gamma_positive ell hell)))

/-- ACTUAL frequency-jet bank difference at s=-gamma. The derivative of q
is with respect to nu=+gamma, so the frequency-row sign is MINUS i q'. -/
theorem gasc_bank_difference (ell:ℕ) (hell:2≤ell) {X : ℝ} (hX : 0<X) :
    (gascUPJet ell 1 X).1-(gascUPJet ell (-1) X).1 =
      -Complex.I*(gascQPrime ell:ℂ)*RightJost.value .axial ell 1 (gascGamma ell) X ∧
    (gascUPJet ell 1 X).2-(gascUPJet ell (-1) X).2 =
      -Complex.I*(gascQPrime ell:ℂ)*RightJost.first .axial ell 1 (gascGamma ell) X := by
  have hG (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :=
    (wae_up_germ_analytic .axial ell hell hσ X).differentiableAt.hasDerivAt
  have h0 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .axial ell σ s X).1)
        (gascUPJet ell σ X).1 (waeAS ell) := by
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (waeAS ell) (hG σ hσ)
  have h1 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .axial ell σ s X).2)
        (gascUPJet ell σ X).2 (waeAS ell) := by
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (waeAS ell) (hG σ hσ)
  have hp0 := ((h0 1 (Or.inl rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hm0 := ((h0 (-1) (Or.inr rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hp1 := ((h1 1 (Or.inl rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hm1 := ((h1 (-1) (Or.inr rfl)).comp (gascGamma ell:ℂ) (hasDerivAt_id (gascGamma ell:ℂ)).neg).comp_ofReal
  have hq := (gasc_q_derivative ell hell).ofReal_comp.const_mul Complex.I
  have hq0 : Complex.I*(niaStrengthReal .axial ell (gascGamma ell):ℂ)=0 := by rw [gasc_q_zero ell hell]; simp
  have hc := gasc_positive_continuous .axial ell hell hX
  have ht0 := strength_derivative_zero_product hq hq0 hc.1
  have ht1 := strength_derivative_zero_product hq hq0 hc.2
  have he0 : (fun ν:ℝ => (bankDerivativeUPState .axial ell 1 (-(ν:ℂ)) X).1-
      (bankDerivativeUPState .axial ell (-1) (-(ν:ℂ)) X).1) =ᶠ[𝓝 (gascGamma ell)]
      (fun ν => Complex.I*(niaStrengthReal .axial ell ν:ℂ)*RightJost.value .axial ell 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
    rw [strength_derivative_real_state .axial ell hell (Or.inl rfl) hν hX,
      strength_derivative_real_state .axial ell hell (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .axial ell hell hν hX).1
  have he1 : (fun ν:ℝ => (bankDerivativeUPState .axial ell 1 (-(ν:ℂ)) X).2-
      (bankDerivativeUPState .axial ell (-1) (-(ν:ℂ)) X).2) =ᶠ[𝓝 (gascGamma ell)]
      (fun ν => Complex.I*(niaStrengthReal .axial ell ν:ℂ)*RightJost.first .axial ell 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (gasc_gamma_positive ell hell)] with ν hν
    rw [strength_derivative_real_state .axial ell hell (Or.inl rfl) hν hX,
      strength_derivative_real_state .axial ell hell (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .axial ell hell hν hX).2
  have hu0 := (hp0.sub hm0).unique (ht0.congr_of_eventuallyEq he0)
  have hu1 := (hp1.sub hm1).unique (ht1.congr_of_eventuallyEq he1)
  change (gascUPJet ell 1 X).1*(-1)-(gascUPJet ell (-1) X).1*(-1) = _ at hu0
  change (gascUPJet ell 1 X).2*(-1)-(gascUPJet ell (-1) X).2*(-1) = _ at hu1
  constructor
  · linear_combination -hu0
  · linear_combination -hu1


end RWZ
