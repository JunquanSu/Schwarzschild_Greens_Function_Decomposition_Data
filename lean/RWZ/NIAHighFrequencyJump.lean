import RWZ.NIAHighFrequencySelectedState

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

theorem regular_bank_green_selected (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hσ : σ=1 ∨ σ= -1) (hs : s∈closedBall (-(R:ℂ)) a)
    (hd : 0≤(damping s σ).re)
    (hA : PhysicalIncidenceProjector.hatA p ell hell a R σ s≠0) (X Y : ℝ) :
    regularBankGreen p ell hell a R σ s X Y=
      normalizedH p ell hell R (min X Y) s*ContinuedUP.value p ell σ s (max X Y)/
        selectedW p ell hell R σ (max X Y) s := by
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell ha hR hs).2.2.2.1
  rw [selected_w_incidence p ell hell ha hR hσ hs hd]
  unfold regularBankGreen normalizedH
  field_simp [normalizing_phase_nonzero s,hs0,hA]
  ring

/-- Exact physical jump of the ACTUAL regularized bank germs, including
horizon lattice points. Both W's are the selected horizon/full-UP W's;
the right-basis W alone never fixes this normalization. -/
theorem regular_density_germ_jump (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R ν : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hν : 0<ν) (hs : -(ν:ℂ)∈closedBall (-(R:ℂ)) a)
    (hAr : PhysicalIncidenceProjector.hatA p ell hell a R 1 (-(ν:ℂ))≠0)
    (hAl : PhysicalIncidenceProjector.hatA p ell hell a R (-1) (-(ν:ℂ))≠0)
    (X Y : ℝ) :
    regularDensity p ell hell a R ν X Y=
      (regularBankGreen p ell hell a R 1 (-(ν:ℂ)) X Y-
        regularBankGreen p ell hell a R (-1) (-(ν:ℂ)) X Y)/(2*(Real.pi:ℂ)*Complex.I) := by
  have hd (σ : ℝ) : 0≤(damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have hs0 : -(ν:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hw (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
      (hA : PhysicalIncidenceProjector.hatA p ell hell a R σ (-(ν:ℂ))≠0) :
      selectedW p ell hell R σ (max X Y) (-(ν:ℂ))≠0 := by
    rw [selected_w_incidence p ell hell ha hR hσ hs (hd σ)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0)
      (normalizing_phase_nonzero _)) hA
  have hr := hw 1 (Or.inl rfl) hAr
  have hl := hw (-1) (Or.inr rfl) hAl
  have hquot := nia_density_quotient_algebra
    (normalizedH p ell hell R (max X Y) (-(ν:ℂ)))
    (normalizedHX p ell hell R (max X Y) (-(ν:ℂ)))
    (ContinuedUP.value p ell 1 (-(ν:ℂ)) (max X Y)) (ContinuedUP.first p ell 1 (-(ν:ℂ)) (max X Y))
    (ContinuedUP.value p ell (-1) (-(ν:ℂ)) (max X Y)) (ContinuedUP.first p ell (-1) (-(ν:ℂ)) (max X Y)) hr hl
  change ContinuedUP.value p ell 1 (-(ν:ℂ)) (max X Y)/selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))-
      ContinuedUP.value p ell (-1) (-(ν:ℂ)) (max X Y)/selectedW p ell hell R (-1) (max X Y) (-(ν:ℂ))=
    normalizedH p ell hell R (max X Y) (-(ν:ℂ))*
      wronskian (ContinuedUP.value p ell 1 (-(ν:ℂ)) (max X Y)) (ContinuedUP.first p ell 1 (-(ν:ℂ)) (max X Y))
        (ContinuedUP.value p ell (-1) (-(ν:ℂ)) (max X Y)) (ContinuedUP.first p ell (-1) (-(ν:ℂ)) (max X Y))/
      (selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))*selectedW p ell hell R (-1) (max X Y) (-(ν:ℂ))) at hquot
  have hj : regularBankGreen p ell hell a R 1 (-(ν:ℂ)) X Y-
      regularBankGreen p ell hell a R (-1) (-(ν:ℂ)) X Y=
      (2*Complex.I*(ν:ℂ)*(niaStrengthReal p ell ν:ℂ))*
        (normalizedH p ell hell R X (-(ν:ℂ))*normalizedH p ell hell R Y (-(ν:ℂ)))/
        ((‖selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))‖^2:ℝ):ℂ) := by
    rw [regular_bank_green_selected p ell hell ha hR (Or.inl rfl) hs (hd 1) hAr,
      regular_bank_green_selected p ell hell ha hR (Or.inr rfl) hs (hd (-1)) hAl]
    rw [show normalizedH p ell hell R (min X Y) (-(ν:ℂ))*
      ContinuedUP.value p ell 1 (-(ν:ℂ)) (max X Y)/selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))-
      normalizedH p ell hell R (min X Y) (-(ν:ℂ))*
      ContinuedUP.value p ell (-1) (-(ν:ℂ)) (max X Y)/selectedW p ell hell R (-1) (max X Y) (-(ν:ℂ))=
      normalizedH p ell hell R (min X Y) (-(ν:ℂ))*
        (ContinuedUP.value p ell 1 (-(ν:ℂ)) (max X Y)/selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))-
          ContinuedUP.value p ell (-1) (-(ν:ℂ)) (max X Y)/selectedW p ell hell R (-1) (max X Y) (-(ν:ℂ))) by ring]
    rw [hquot,nia_density_pair_W p ell hell hν,
      selected_w_real_conjugate p ell hell ha hR hν hs,Complex.mul_conj']
    have hxy : normalizedH p ell hell R (min X Y) (-(ν:ℂ))*normalizedH p ell hell R (max X Y) (-(ν:ℂ))=
        normalizedH p ell hell R X (-(ν:ℂ))*normalizedH p ell hell R Y (-(ν:ℂ)) := by
      rcases le_total X Y with h|h <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,mul_comm]
    push_cast
    calc
      _=(2*Complex.I*(ν:ℂ)*(niaStrengthReal p ell ν:ℂ))*
        (normalizedH p ell hell R (min X Y) (-(ν:ℂ))*normalizedH p ell hell R (max X Y) (-(ν:ℂ)))/
        (‖selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))‖:ℂ)^2 := by ring
      _=_ := by rw [hxy]
  rw [hj,←normalized_density_eq]
  have hn : ‖selectedW p ell hell R 1 (max X Y) (-(ν:ℂ))‖=
      2*ν*‖normalizedA p ell hell a R (-(ν:ℂ))‖ := by
    rw [selected_w_incidence p ell hell ha hR (Or.inl rfl) hs (hd 1)]
    rw [mul_assoc (-2*-(ν:ℂ))]
    change ‖(-2*-(ν:ℂ))*normalizedA p ell hell a R (-(ν:ℂ))‖=_
    rw [norm_mul]
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
  rw [hn]
  unfold gapDensity
  rw [normalized_h_real p ell hell ha hR hs Y]
  push_cast
  have hAn : normalizedA p ell hell a R (-(ν:ℂ))≠0 :=
    mul_ne_zero (normalizing_phase_nonzero _) hAr
  field_simp [Complex.ofReal_ne_zero.mpr hν.ne',Complex.I_ne_zero,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hAn)]
  ring

end RWZ.NIAHighFrequency
