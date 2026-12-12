import RWZ.GeneralASStokesContourTransport

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1700000

theorem gasc_xi_outgoing_W (ell:ℕ) (hell:2≤ell) (X:ℝ) :
    wronskian (specialXi (multipoleL ell) X:ℂ) ((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)
      (asOutgoingReal ell X) (deriv (asOutgoingReal ell) X)=
        (removableASIndex ell:ℂ)*((multipoleL ell-2:ℝ):ℂ) := by
  have hx : (specialXi (multipoleL ell) X:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) X).ne'
  have hd : ((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)=
      -physicalDarbouxU (multipoleL ell) X*(specialXi (multipoleL ell) X:ℂ) := by
    rw [(special_xi_derivative (multipole_L_bound ell hell) X).deriv]
    push_cast
    rfl
  have hc := wae_DU ell hell X
  dsimp only [waeZUp] at hc
  have hh : (specialXi (multipoleL ell) X:ℂ)*
      (deriv (asOutgoingReal ell) X+physicalDarbouxU (multipoleL ell) X*asOutgoingReal ell X)=
        (removableASIndex ell:ℂ)*((multipoleL ell-2:ℝ):ℂ) := by
    rw [hc]
    field_simp [hx]
  rw [wronskian,hd]
  linear_combination hh

/-- Actual two-row frequency-jet W difference, normalized at every
finite X. The factor is N=2gamma, not the ell2-specific numeral8. -/
theorem gasc_actual_jet_W (ell:ℕ) (hell:2≤ell) (X:ℝ) :
    wronskian (asOutgoingReal ell X) (deriv (asOutgoingReal ell) X)
      ((gascUPJet ell 1 X).1-(gascUPJet ell (-1) X).1)
      ((gascUPJet ell 1 X).2-(gascUPJet ell (-1) X).2)=
        (removableASIndex ell:ℂ)*Complex.I*(gascQPrime ell:ℂ) := by
  have hb : ((multipoleL ell-2:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  have hδ := gasc_bank_xi_global ell hell X
  have h0 := congrArg Prod.fst hδ
  have h1 := congrArg Prod.snd hδ
  change (gascUPJet ell 1 X).1-(gascUPJet ell (-1) X).1=
    (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*(specialXi (multipoleL ell) X:ℂ) at h0
  change (gascUPJet ell 1 X).2-(gascUPJet ell (-1) X).2=
    (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ) at h1
  calc
    _ = (Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*
        wronskian (specialXi (multipoleL ell) X:ℂ) ((deriv (specialXi (multipoleL ell)) X:ℝ):ℂ)
          (asOutgoingReal ell X) (deriv (asOutgoingReal ell) X) := by
      rw [wronskian,h0,h1]
      dsimp [wronskian]
      ring
    _ = _ := by
      rw [gasc_xi_outgoing_W ell hell X]
      push_cast at hb ⊢
      field_simp [hb]
      <;> ring

end RWZ
