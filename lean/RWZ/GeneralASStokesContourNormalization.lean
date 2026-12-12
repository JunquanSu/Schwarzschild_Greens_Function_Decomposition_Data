import RWZ.GeneralASStokesContourBanks

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

/-- Actual positive-frequency UP normalization, derived from the actual
ordered basis W=N and the actual outgoing Darboux row. -/
theorem gasc_positive_AS (ell:ℕ) (hell:2≤ell) {X:ℝ} (hX:0<X) :
    RightJost.value .axial ell 1 (gascGamma ell:ℂ) X=
      (specialXi (multipoleL ell) X:ℂ)/((multipoleL ell-2:ℝ):ℂ) ∧
    RightJost.first .axial ell 1 (gascGamma ell:ℂ) X=
      ((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)/((multipoleL ell-2:ℝ):ℂ) := by
  have hg : (gascGamma ell:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (gasc_gamma_positive ell hell).ne'
  have hd (σ:ℝ) : 0≤(ExteriorJost.damping (waeAS ell) σ).re := by
    simp [waeAS,ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]
  have hp := exterior_parity_closed_state ell hell (Or.inl rfl) hX hg
    (by simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re])
  have hann : RightJost.first .axial ell 1 (gascGamma ell:ℂ) X+
      physicalDarbouxU (multipoleL ell) X*RightJost.value .axial ell 1 (gascGamma ell:ℂ) X=0 := by
    simpa only [sub_self,zero_mul] using hp.1.symm
  have he := (ContinuedUP.state_eq_spatial .axial ell hell (Or.inr rfl)
    (wae_as_nonzero ell hell) (hd (-1)) hX).symm.trans
      (as_outgoing_actual_global_state ell hell (Or.inr rfl) X)
  have hw0 := RightJost.basisW_eq .axial ell hell (Or.inr rfl)
    (wae_as_nonzero ell hell) (hd (-1)) hX
  have he0 := congrArg Prod.fst he
  have he1 := congrArg Prod.snd he
  dsimp only [Prod.fst,Prod.snd] at he0 he1
  simp only [RightJost.basisW,waeAS,neg_neg] at hw0
  rw [waeAS] at he0 he1
  rw [he0,he1] at hw0
  have hw : wronskian (RightJost.value .axial ell 1 (gascGamma ell:ℂ) X)
      (RightJost.first .axial ell 1 (gascGamma ell:ℂ) X)
      (asOutgoingReal ell X) (deriv (asOutgoingReal ell) X)=(removableASIndex ell:ℂ) := by
    rw [gasc_frequency]
    convert hw0 using 1 <;> dsimp [gascGamma] <;> ring
  have hx : (specialXi (multipoleL ell) X:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) X).ne'
  have hb : ((multipoleL ell-2:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  have hn : (removableASIndex ell:ℂ)≠0 := by exact_mod_cast (removable_as_index_positive ell hell).ne'
  have hc := wae_DU ell hell X
  dsimp only [waeZUp] at hc
  have hv : RightJost.value .axial ell 1 (gascGamma ell:ℂ) X=
      (specialXi (multipoleL ell) X:ℂ)/((multipoleL ell-2:ℝ):ℂ) := by
    apply (eq_div_iff hb).mpr
    have hh : RightJost.value .axial ell 1 (gascGamma ell:ℂ) X*
        ((removableASIndex ell:ℂ)*(((multipoleL ell-2:ℝ):ℂ)/(specialXi (multipoleL ell) X:ℂ)))=
          (removableASIndex ell:ℂ) := by
      rw [←hc]
      dsimp [wronskian] at hw
      linear_combination hw+asOutgoingReal ell X*hann
    field_simp [hx] at hh
    apply mul_left_cancel₀ hn
    push_cast
    linear_combination hh
  refine ⟨hv,?_⟩
  rw [(special_xi_derivative (multipole_L_bound ell hell) X).deriv]
  push_cast
  rw [hv] at hann
  dsimp [physicalDarbouxU] at hann ⊢
  push_cast at hann ⊢
  linear_combination hann

theorem gasc_bank_xi (ell:ℕ) (hell:2≤ell) {X:ℝ} (hX:0<X) :
    gascUPJet ell 1 X-gascUPJet ell (-1) X=
      (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ)) •
        ((specialXi (multipoleL ell) X:ℂ),((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)) := by
  have hb := gasc_bank_difference ell hell hX
  rw [(gasc_positive_AS ell hell hX).1] at hb
  rw [(gasc_positive_AS ell hell hX).2] at hb
  apply Prod.ext
  · change (gascUPJet ell 1 X).1-(gascUPJet ell (-1) X).1=
      (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*(specialXi (multipoleL ell) X:ℂ)
    linear_combination hb.1
  · change (gascUPJet ell 1 X).2-(gascUPJet ell (-1) X).2=
      (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)
    linear_combination hb.2

end RWZ
