import RWZ.GeneralASWalkEvaluationFullKernel

namespace RWZ
open Set Filter ExteriorJost GreenKernel
open scoped Topology

theorem wasc_source_scalar (r c p x : ℂ) (hp : p≠0) (hx : x≠0)
    (h : r*(p/x)=c/(p*x)) : r=c/p^2 := by
  apply (eq_div_iff (pow_ne_zero 2 hp)).mpr
  field_simp [hp,hx] at h
  apply mul_right_cancel₀ hx
  linear_combination h

/-- ACTUAL primitive source coefficient: equality of two proved Laurent
limits, not a desired coefficient or polar Green residue hypothesis. -/
theorem wasc_actual_polar_source_residue (ell : ℕ) (hell : 2≤ell) :
    physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) (removableASIndex ell)=
      (ghcActualCH ell:ℂ)/((multipoleL ell+1:ℝ):ℂ)^2 := by
  letI : NeBot (𝓝[rayDampingDomain 1] (waeAS ell)) :=
    strict_boundary_filter_neBot (Or.inl rfl) (by rw [wae_as_damping ell hell (Or.inl rfl)])
  have hf : (removableASIndex ell:ℂ)/2=(darbouxGamma (multipoleL ell):ℂ) := by
    have h : (removableASIndex ell:ℂ)=2*(darbouxGamma (multipoleL ell):ℂ) :=
      by exact_mod_cast removable_as_index_frequency ell
    rw [h]
    ring
  have h := (special_polar_laurent (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) hf 0).mono_left (wae_bank_le_punctured ell 1)
  have hh := wae_polar_incoming_residue ell hell (σ:=1) (Or.inl rfl) 0
  simp only [wae_incoming_polar,waeAS,sub_neg_eq_add] at hh
  have he := tendsto_nhds_unique h hh
  dsimp [specialInverseXi] at he
  exact wasc_source_scalar _ _ _ _
    (Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith))
    (Complex.ofReal_ne_zero.mpr (special_xi_positive (multipole_L_bound ell hell) 0).ne') he

theorem wasc_actual_source_explicit (ell : ℕ) (hell : 2≤ell) :
    physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) (removableASIndex ell)=
      (ghcPrintedCH ell:ℂ)/((multipoleL ell+1:ℝ):ℂ)^2 := by
  rw [wasc_actual_polar_source_residue ell hell,wae_actual_ch_equals_printed ell hell]

theorem wasc_actual_source_nonzero (ell : ℕ) (hell : 2≤ell) :
    physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) (removableASIndex ell)≠0 := by
  rw [wasc_actual_polar_source_residue ell hell]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (ghc_actual_ch_negative ell hell).ne)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)))

theorem wasc_actual_source_real_negative (ell : ℕ) (hell : 2≤ell) :
    (physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) (removableASIndex ell)).re<0 := by
  rw [wasc_actual_polar_source_residue ell hell]
  rw [←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (ghc_actual_ch_negative ell hell)
    (sq_pos_of_pos (by have := multipole_L_bound ell hell; linarith))

theorem wasc_control_source_ell_two :
    physicalSourceResidue (physicalZerilliCoeff 2) 8= -(310604:ℂ)/(147*(Real.exp 8:ℂ)) := by
  have h := wasc_actual_polar_source_residue 2 (by norm_num)
  norm_num [multipoleL,removableASIndex] at h
  rw [h,ghc_actual_ch_ell_two]
  push_cast
  ring

theorem wasc_source_basis_scalar (c p x : ℂ) (hp : p≠0) :
    c/(p*x)=(c/p^2)*(p/x) := by
  calc
    _ = (p*p⁻¹)*(c/(p*x)) := by rw [mul_inv_cancel₀ hp,one_mul]
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring

theorem wasc_actual_green_source_factor (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    waeZResidue ell X Y=
      physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) (removableASIndex ell)*
        specialInverseXi (multipoleL ell) (min X Y)*waeZUp ell (max X Y)/(ghcActualW ell:ℂ) := by
  rw [waeZResidue,wasc_actual_polar_source_residue ell hell,specialInverseXi,
    ←wasc_source_basis_scalar _ _ _ (Complex.ofReal_ne_zero.mpr
      (by have := multipole_L_bound ell hell; linarith))]

noncomputable def wascRWAction (ell : ℕ) (f : ℝ→ℂ) (a b X : ℝ) : ℂ :=
  ∫ t in a..b, waeRWValue ell X t*f t

/-- The ACTUAL common RW AS kernel is a finite-interval right-inverse with
source +f. The nonzero denominator comes from the proved physical order. -/
theorem wasc_actual_rw_right_inverse (ell : ℕ) (hell : 2≤ell)
    {f : ℝ→ℂ} (hf : Continuous f) {a b X : ℝ} (ha : a<X) (hb : X<b) :
    deriv (deriv (wascRWAction ell f a b)) X=
      ((waeAS ell)^2+(physicalRW (multipoleL ell) X:ℂ))*wascRWAction ell f a b X+f X := by
  have he : wascRWAction ell f a b=finiteKernelIntegral (waeFiniteIN ell hell) (waeFiniteUP ell hell) f a b := by
    funext Y
    dsimp [wascRWAction,finiteKernelIntegral]
    simp_rw [wae_rw_source_kernel ell hell]
  rw [he]
  exact finiteKernelIntegral_ode _ _
    (by rw [wae_finite_denominator]; exact Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)) hf ha hb

end RWZ
