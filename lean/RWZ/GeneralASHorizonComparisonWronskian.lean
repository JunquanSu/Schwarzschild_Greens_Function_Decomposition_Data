import RWZ.GeneralASHorizonComparisonSign
import RWZ.GeneralASOutgoingSelection

namespace RWZ

theorem ghc_actual_in_basis (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    chFiniteField (multipoleL ell) (removableASIndex ell) X=
      chPhi (multipoleL ell) X+(ghcActualCH ell:ℂ)*chPsi (multipoleL ell) X := by
  rw [ch_integer_ell_selection ell hell X,ghc_actual_ch_real ell hell,chPsi]
  ring

theorem ghc_actual_in_derivative (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X=
      deriv (chPhi (multipoleL ell)) X+
        (ghcActualCH ell:ℂ)*deriv (chPsi (multipoleL ell)) X := by
  have he := funext (ghc_actual_in_basis ell hell)
  rw [he]
  exact ((ch_phi_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt.add
    (((ch_psi_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt).const_mul _)).deriv

theorem ghc_combination_wronskian (p p' q q' c d o : ℂ) :
    wronskian (p+c*q) (p'+c*q') (d*(o*p+q)) (d*(o*p'+q'))=
      d*(1-c*o)*wronskian p p' q q' := by
  unfold wronskian
  ring

noncomputable def ghcActualW (ell : ℕ) : ℝ :=
  (removableASIndex ell:ℝ)*(multipoleL ell-2)*(asOutgoingCO ell-ghcActualCH ell)/
    ((multipoleL ell+1)*asOutgoingCO ell)

/-- The actual removable IN and either actual closed UP bank have this
Wronskian. Its general nonvanishing still requires the CH/CO comparison. -/
theorem ghc_actual_wronskian (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    wronskian (chFiniteField (multipoleL ell) (removableASIndex ell) X)
      (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) X)
      (ContinuedUP.state .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ)) X).1
      (ContinuedUP.state .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ)) X).2=
      (ghcActualW ell:ℂ) := by
  rw [as_outgoing_actual_global_state ell hell hσ X,
    ghc_actual_in_basis ell hell X,ghc_actual_in_derivative ell hell X,
    asOutgoingReal,(as_outgoing_real_derivative ell hell X).deriv,
    ghc_combination_wronskian,ch_basis_wronskian (multipole_L_bound ell hell) X]
  have hp : (multipoleL ell+1:ℝ)≠0 := by have := multipole_L_bound ell hell; linarith
  have ho := as_integer_ell_omega_one_nonzero ell hell
  have hpc : (multipoleL ell:ℂ)+1≠0 := by exact_mod_cast hp
  have hpcr : (1:ℂ)+(multipoleL ell:ℂ)≠0 := by simpa only [add_comm] using hpc
  dsimp [ghcActualW,asOutgoingCO]
  push_cast
  field_simp [hp,ho,hpc,hpcr,Complex.ofReal_ne_zero.mpr hp,Complex.ofReal_ne_zero.mpr ho]
  <;> ring

end RWZ
