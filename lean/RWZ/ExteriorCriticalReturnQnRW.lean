import RWZ.ExteriorCriticalReturnQnValue

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint MeasureTheory
open scoped Topology ComplexConjugate

noncomputable def qnUpError (ell : ℕ) : ℝ :=
  Real.exp (potentialMass (physicalPotential .axial ell))*potentialMass (physicalPotential .axial ell)

theorem qn_up_error_nonnegative (ell : ℕ) : 0 ≤ qnUpError ell := by
  have hQ : 0 ≤ potentialMass (physicalPotential .axial ell) := integral_nonneg (fun x => abs_nonneg _)
  exact mul_nonneg (Real.exp_pos _).le hQ

/-- ACTUAL RW strength, all large real damping parameters, including all
horizon lattice points. Actual return, actual conjugate bank and actual
positive-UP envelope discharge the complete scalar stability chain. -/
theorem actual_rw_qn_asymptotic (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ ν0 C : ℝ, 0 < ν0 ∧ 0 < C ∧ ∀ ν : ℝ, ν0 ≤ ν →
      |niaStrengthReal .axial ell ν-4*Real.cos (2*Real.pi*ν)| ≤ C/sqrt ν := by
  let B := max ExteriorCollar.farHeight (Real.pi+2)+1
  have hB : max ExteriorCollar.farHeight (Real.pi+2) < B := lt_add_one _
  obtain ⟨R0,C,hR0,hC,hvalue⟩ := qn_actual_down_value ell hell (a:=1) (by norm_num) hB
  let P := qnUpError ell
  have hP : 0 ≤ P := qn_up_error_nonnegative ell
  refine ⟨max R0 (max 1 (2*P+1)),4*Real.exp 1*C+8*P,
    lt_of_lt_of_le hR0 (le_max_left _ _),by positivity,?_⟩
  intro ν hν
  have hνR : R0 ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hνP : 2*P+1 ≤ ν := (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  have hνp : 0 < ν := by linarith
  have hX : 0 < 1/ν := one_div_pos.mpr hνp
  let U := RightJost.value .axial ell 1 (-(ν:ℂ)) (1/ν)
  let F := RightJost.piaNormalizedUp .axial ell ν (1/ν)
  have hU : ‖U-qnModelValue ν‖ ≤ C/sqrt ν := hvalue ν hνR
  have hF : ‖F-1‖ ≤ P/ν := RightJost.pia_endpoint_up_unit_error .axial ell hell hν1 hX
  have hsmall : ‖F-1‖ ≤ 1/2 := hF.trans ((div_le_iff₀ hνp).mpr (by linarith))
  have hjump : Complex.I*(niaStrengthReal .axial ell ν:ℂ)*F =
      (Real.exp 1:ℂ)*(U-conj U) := by
    have hd := (cut_strength_real_discontinuity .axial ell hell hνp hX).1
    have hc := (cut_reality_real_bank_state .axial ell hell (σ:=1) (s:= -ν)
      (Or.inl rfl) (neg_ne_zero.mpr hνp.ne') hX).1
    simp only [neg_one_mul,Complex.ofReal_neg] at hc
    rw [hc] at hd
    have hn : F=(Real.exp 1:ℂ)*RightJost.value .axial ell 1 (ν:ℂ) (1/ν) := by
      unfold F RightJost.piaNormalizedUp
      have he : (ν:ℂ)*((1/ν:ℝ):ℂ)=1 := by
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hνp.ne']
      rw [he,Complex.ofReal_exp]
      norm_num
    rw [hn]
    dsimp only [U]
    rw [hd]
    ring
  have hq0 : |4*Real.cos (2*Real.pi*ν)| ≤ 4 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith only [Real.abs_cos_le_one (2*Real.pi*ν)]
  have he := qn_scalar_error hjump (qn_model_jump ν) hU hF hsmall hq0
  have hs : sqrt ν ≤ ν := by
    nlinarith only [sq_sqrt hνp.le,sqrt_nonneg ν,hν1]
  have hp := div_le_div_of_nonneg_left hP (sqrt_pos.mpr hνp) hs
  apply he.trans
  calc
    _ ≤ 4*Real.exp 1*(C/sqrt ν)+8*(P/sqrt ν) := by linarith only [hp]
    _ = _ := by ring

end RWZ.ExteriorCriticalReturn
