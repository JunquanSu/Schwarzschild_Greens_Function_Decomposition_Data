import RWZ.GeneralASStokesContourWronskian

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1800000

/-- Actual selected full RW denominator derivative difference. Every
frequency derivative is of the analytic bank germ, including the horizon. -/
theorem gasc_actual_W_difference (ell:ℕ) (hell:2≤ell) :
    deriv (waeWGerm ell 1) (waeAS ell)-deriv (waeWGerm ell (-1)) (waeAS ell)=
      Complex.I*(gascQPrime ell:ℂ)*(ghcActualCH ell:ℂ)/
        (((multipoleL ell-2:ℝ):ℂ)*((multipoleL ell+1:ℝ):ℂ)) := by
  have hh := (wae_hstate_analytic ell hell 0).differentiableAt.hasDerivAt
  have hd (σ:ℝ) (hσ:σ=1 ∨ σ=-1) :
      deriv (waeWGerm ell σ) (waeAS ell)=
        wronskian (deriv (waeHState ell 0) (waeAS ell)).1 (deriv (waeHState ell 0) (waeAS ell)).2
          (asOutgoingReal ell 0) (deriv (asOutgoingReal ell) 0)+
        wronskian (chFiniteField (multipoleL ell) (removableASIndex ell) 0)
          (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) 0)
          (gascUPJet ell σ 0).1 (gascUPJet ell σ 0).2 := by
    have hu := (wae_up_germ_analytic .axial ell hell hσ 0).differentiableAt.hasDerivAt
    have hs := (strength_derivative_state_W hh hu).deriv
    change deriv (waeWGerm ell σ) (waeAS ell)= _ at hs
    rw [wae_hstate_at_AS ell hell,wae_up_germ_at_AS .axial ell hell hσ,waeAS,
      as_outgoing_actual_global_state ell hell hσ] at hs
    exact hs
  have hδ := gasc_bank_xi_global ell hell 0
  have h0 := congrArg Prod.fst hδ
  have h1 := congrArg Prod.snd hδ
  change (gascUPJet ell 1 0).1-(gascUPJet ell (-1) 0).1=
    (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*(specialXi (multipoleL ell) 0:ℂ) at h0
  change (gascUPJet ell 1 0).2-(gascUPJet ell (-1) 0).2=
    (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*((deriv (specialXi (multipoleL ell)) 0:ℝ):ℂ) at h1
  have hxi : ((deriv (specialXi (multipoleL ell)) 0:ℝ):ℂ)=
      -physicalDarbouxU (multipoleL ell) 0*(specialXi (multipoleL ell) 0:ℂ) := by
    rw [(special_xi_derivative (multipole_L_bound ell hell) 0).deriv]
    push_cast
    rfl
  have hdf := wae_DF ell hell 0
  have hph : ((multipoleL ell+1:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  have hx : (specialXi (multipoleL ell) 0:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) 0).ne'
  have hw : wronskian (chFiniteField (multipoleL ell) (removableASIndex ell) 0)
      (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) 0)
      (specialXi (multipoleL ell) 0:ℂ) ((deriv (specialXi (multipoleL ell)) 0:ℝ):ℂ)=
        -(ghcActualCH ell:ℂ)/((multipoleL ell+1:ℝ):ℂ) := by
    have hm := (eq_div_iff (mul_ne_zero hph hx)).mp hdf
    apply (eq_div_iff hph).mpr
    rw [wronskian,hxi]
    linear_combination -hm
  rw [hd 1 (Or.inl rfl),hd (-1) (Or.inr rfl)]
  calc
    _ = wronskian (chFiniteField (multipoleL ell) (removableASIndex ell) 0)
        (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) 0)
        ((gascUPJet ell 1 0).1-(gascUPJet ell (-1) 0).1)
        ((gascUPJet ell 1 0).2-(gascUPJet ell (-1) 0).2) := by simp [wronskian]; ring
    _ = (-Complex.I*(gascQPrime ell:ℂ)/((multipoleL ell-2:ℝ):ℂ))*
        wronskian (chFiniteField (multipoleL ell) (removableASIndex ell) 0)
          (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) 0)
          (specialXi (multipoleL ell) 0:ℂ) ((deriv (specialXi (multipoleL ell)) 0:ℝ):ℂ) := by
      rw [wronskian,h0,h1]
      dsimp [wronskian]
      ring
    _ = _ := by
      rw [hw]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end RWZ
