import RWZ.SpecialFrequencyStrengthDerivativeGerm

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def strengthDerivativeJet (σ X : ℝ) : RadialState :=
  deriv (fun s => bankDerivativeUPState .axial 2 σ s X) (-4)

/-- Only continuity of the second factor is needed at a zero of the
first. In particular no unsupported endpoint frequency derivative enters. -/
theorem strength_derivative_zero_product {f g : ℝ → ℂ} {a : ℂ} {x : ℝ}
    (hf : HasDerivAt f a x) (h0 : f x=0) (hg : ContinuousAt g x) :
    HasDerivAt (fun y => f y*g y) (a*g x) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).mul
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  convert ht using 1
  funext y
  simp only [slope_def_module,h0,zero_mul,sub_zero,Complex.real_smul]
  ring

theorem strength_derivative_positive_continuous {X : ℝ} (hX : 0<X) :
    ContinuousAt (fun ν:ℝ => RightJost.value .axial 2 1 (ν:ℂ) X) 4 ∧
    ContinuousAt (fun ν:ℝ => RightJost.first .axial 2 1 (ν:ℂ) X) 4 := by
  have hc := ExteriorJost.outgoing_closed_parameter_continuous .axial 2 (by norm_num)
    hX (Or.inl rfl) 0
  have hm : MapsTo (fun ν:ℝ => (ν:ℂ)) (Ioi 0) (ExteriorJost.closedRayDamping 1) := by
    simpa using RightJost.pia_real_parameter_maps 1 1 (by norm_num)
  have hv := hc.1.comp (by fun_prop : ContinuousOn (fun ν:ℝ => (ν:ℂ)) (Ioi 0)) hm
  have hp := hc.2.comp (by fun_prop : ContinuousOn (fun ν:ℝ => (ν:ℂ)) (Ioi 0)) hm
  constructor
  · apply ((hv.congr (fun ν _ => RightJost.value_eq_outgoing .axial 2 1 (ν:ℂ) X)).continuousAt
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<4)))
  · apply ((hp.congr (fun ν hν => RightJost.first_eq_outgoing .axial 2 (by norm_num)
      (Or.inl rfl) (hm hν).2 (hm hν).1 hX)).continuousAt
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<4)))

/-- ACTUAL frequency-jet bank difference at s=-4. The derivative of q
is with respect to nu=+4, so the frequency-row sign is MINUS i q'. -/
theorem strength_derivative_bank_difference {X : ℝ} (hX : 0<X) :
    (strengthDerivativeJet 1 X).1-(strengthDerivativeJet (-1) X).1 =
      -Complex.I*(strengthDerivativeActual:ℂ)*RightJost.value .axial 2 1 4 X ∧
    (strengthDerivativeJet 1 X).2-(strengthDerivativeJet (-1) X).2 =
      -Complex.I*(strengthDerivativeActual:ℂ)*RightJost.first .axial 2 1 4 X := by
  have hG (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :=
    (bank_derivative_UP_disk .axial 2 (by norm_num) hσ X (-4) (by simp)).differentiableAt.hasDerivAt
  have h0 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .axial 2 σ s X).1)
        (strengthDerivativeJet σ X).1 (-4) := by
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (-4) (hG σ hσ)
  have h1 (σ : ℝ) (hσ : σ=1 ∨ σ=-1) :
      HasDerivAt (fun s => (bankDerivativeUPState .axial 2 σ s X).2)
        (strengthDerivativeJet σ X).2 (-4) := by
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (-4) (hG σ hσ)
  have hp0 := ((h0 1 (Or.inl rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hm0 := ((h0 (-1) (Or.inr rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hp1 := ((h1 1 (Or.inl rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hm1 := ((h1 (-1) (Or.inr rfl)).comp 4 (hasDerivAt_id (4:ℂ)).neg).comp_ofReal
  have hq := strength_derivative_actual_exists.ofReal_comp.const_mul Complex.I
  have hq0 : Complex.I*(niaStrengthReal .axial 2 4:ℂ)=0 := by rw [strength_derivative_actual_zero]; simp
  have hc := strength_derivative_positive_continuous hX
  have ht0 := strength_derivative_zero_product hq hq0 hc.1
  have ht1 := strength_derivative_zero_product hq hq0 hc.2
  have he0 : (fun ν:ℝ => (bankDerivativeUPState .axial 2 1 (-(ν:ℂ)) X).1-
      (bankDerivativeUPState .axial 2 (-1) (-(ν:ℂ)) X).1) =ᶠ[𝓝 4]
      (fun ν => Complex.I*(niaStrengthReal .axial 2 ν:ℂ)*RightJost.value .axial 2 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
    rw [strength_derivative_real_state .axial 2 (by norm_num) (Or.inl rfl) hν hX,
      strength_derivative_real_state .axial 2 (by norm_num) (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .axial 2 (by norm_num) hν hX).1
  have he1 : (fun ν:ℝ => (bankDerivativeUPState .axial 2 1 (-(ν:ℂ)) X).2-
      (bankDerivativeUPState .axial 2 (-1) (-(ν:ℂ)) X).2) =ᶠ[𝓝 4]
      (fun ν => Complex.I*(niaStrengthReal .axial 2 ν:ℂ)*RightJost.first .axial 2 1 (ν:ℂ) X) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<4)] with ν hν
    rw [strength_derivative_real_state .axial 2 (by norm_num) (Or.inl rfl) hν hX,
      strength_derivative_real_state .axial 2 (by norm_num) (Or.inr rfl) hν hX]
    exact (cut_strength_real_discontinuity .axial 2 (by norm_num) hν hX).2
  have hu0 := (hp0.sub hm0).unique (ht0.congr_of_eventuallyEq he0)
  have hu1 := (hp1.sub hm1).unique (ht1.congr_of_eventuallyEq he1)
  change (strengthDerivativeJet 1 X).1*(-1)-(strengthDerivativeJet (-1) X).1*(-1) = _ at hu0
  change (strengthDerivativeJet 1 X).2*(-1)-(strengthDerivativeJet (-1) X).2*(-1) = _ at hu1
  constructor
  · norm_num only [Complex.ofReal_ofNat] at hu0
    linear_combination -hu0
  · norm_num only [Complex.ofReal_ofNat] at hu1
    linear_combination -hu1

end RWZ
