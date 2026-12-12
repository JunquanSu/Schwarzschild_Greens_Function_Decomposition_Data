import RWZ.GeneralASWalkEvaluationKernelFiniteParts

namespace RWZ

theorem wae_control_W2 : ghcActualW 2=(700009:ℝ)/917504 := by
  rw [ghcActualW,ghc_co_ell_two,ghc_actual_ch_ell_two]
  norm_num [multipoleL,removableASIndex]
  have h := Real.exp_ne_zero (8:ℝ)
  field_simp [h]
  <;> ring

theorem wae_control_polar_residue_ell_two (X Y : ℝ) :
    waeZResidue 2 X Y=fullKernelZResidue X Y := by
  rw [waeZResidue,wae_control_W2]
  have hc : (ghcActualCH 2:ℂ)=chSelected 6 8 := by
    have h := ghc_actual_ch_real 2 (by norm_num)
    norm_num [multipoleL,removableASIndex] at h
    exact h.symm
  rw [hc]
  norm_num only [multipoleL,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at *
  norm_num [waeZUp,fullKernelZResidue,fullKernelZUp,multipoleL]

theorem wae_control_unit_source (ell : ℕ) (hell : 2≤ell) (Y : ℝ) :
    derivWithin (fun X => waeRWValue ell X Y) (Set.Ici Y) Y-
      derivWithin (fun X => waeRWValue ell X Y) (Set.Iic Y) Y=1 :=
  wae_rw_source_jump ell hell Y

theorem wae_frequency_residue_scaling (γ : ℝ) (k R : ℂ) :
    R/(-Complex.I*k+(γ:ℂ))=(Complex.I*R)/(k+Complex.I*(γ:ℂ)) := by
  have he : -Complex.I*k+(γ:ℂ)= -Complex.I*(k+Complex.I*(γ:ℂ)) := by
    ring_nf
    simp [sub_eq_add_neg]
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,Complex.inv_I,neg_neg]
  ring

end RWZ
