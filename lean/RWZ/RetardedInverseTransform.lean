import RWZ.RetardedInverseL1

namespace RWZ.RetardedInverse
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

noncomputable def modulatedRemainder (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y T ξ : ℝ) : ℂ :=
  Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*lineRemainder p ell hell c hc X Y ξ

noncomputable def remainderIFT (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y T : ℝ) : ℂ :=
  Complex.exp ((c*T:ℝ):ℂ)/(2*Real.pi:ℂ)*
    ∫ ξ : ℝ, modulatedRemainder p ell hell c hc X Y T ξ

theorem modulated_remainder_norm (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y T ξ : ℝ) :
    ‖modulatedRemainder p ell hell c hc X Y T ξ‖=‖lineRemainder p ell hell c hc X Y ξ‖ := by
  unfold modulatedRemainder
  rw [norm_mul,fourier_norm]
  simp

theorem actual_modulated_remainder_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y T : ℝ) :
    Integrable (modulatedRemainder p ell hell c hc X Y T) := by
  obtain ⟨B,hB,_hi,hb⟩ := actual_line_remainder_L1 p ell hell c hc X Y
  have hi : Integrable (fun ξ : ℝ=>B/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
  have hcont : Continuous (modulatedRemainder p ell hell c hc X Y T) := by
    unfold modulatedRemainder
    exact (by fun_prop : Continuous (fun ξ : ℝ=>Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ)))).mul
      (actual_line_remainder_continuous p ell hell c hc X Y)
  exact hi.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ=>by rw [modulated_remainder_norm];exact hb ξ)

/-- Absolute convergence supplies a continuous time remainder without
performing a truncated real-frequency differentiation. Causality and its
weak time source are separate downstream theorems. -/
theorem actual_remainder_IFT_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y : ℝ) : Continuous (remainderIFT p ell hell c hc X Y) := by
  obtain ⟨B,_hB,_hi,hb⟩ := actual_line_remainder_L1 p ell hell c hc X Y
  have hmajor : Integrable (fun ξ : ℝ=>B/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
  have hcont : Continuous (fun T : ℝ=>∫ ξ : ℝ, modulatedRemainder p ell hell c hc X Y T ξ) := by
    apply continuous_of_dominated (bound:=fun ξ : ℝ=>B/(1+ξ^2))
    · intro T
      have hh : Continuous (modulatedRemainder p ell hell c hc X Y T) := by
        unfold modulatedRemainder
        exact (by fun_prop : Continuous (fun ξ : ℝ=>Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ)))).mul
          (actual_line_remainder_continuous p ell hell c hc X Y)
      exact hh.aestronglyMeasurable
    · intro T
      exact Eventually.of_forall fun ξ=>by rw [modulated_remainder_norm];exact hb ξ
    · exact hmajor
    · exact Eventually.of_forall fun ξ=>by unfold modulatedRemainder;fun_prop
  unfold remainderIFT
  exact (by fun_prop : Continuous (fun T : ℝ=>Complex.exp ((c*T:ℝ):ℂ)/(2*Real.pi:ℂ))).mul hcont

theorem actual_remainder_IFT_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y : ℝ) :
    ∃ B : ℝ, 0<B ∧ ∀ T : ℝ,
      ‖remainderIFT p ell hell c hc X Y T‖≤(B/2)*Real.exp (c*T) := by
  obtain ⟨B,hB,hi,hb⟩ := actual_line_remainder_L1 p ell hell c hc X Y
  have hmajor : Integrable (fun ξ : ℝ=>B/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
  refine ⟨B,hB,?_⟩
  intro T
  have hInt : ‖∫ ξ : ℝ,modulatedRemainder p ell hell c hc X Y T ξ‖≤B*Real.pi := by
    calc
      _≤∫ ξ : ℝ,‖modulatedRemainder p ell hell c hc X Y T ξ‖ := norm_integral_le_integral_norm _
      _=∫ ξ : ℝ,‖lineRemainder p ell hell c hc X Y ξ‖ := by simp only [modulated_remainder_norm]
      _≤∫ ξ : ℝ,B/(1+ξ^2) := integral_mono hi.norm hmajor hb
      _=B*Real.pi := by simp only [div_eq_mul_inv];rw [integral_const_mul,integral_univ_inv_one_add_sq]
  unfold remainderIFT
  rw [norm_mul,norm_div,Complex.norm_exp]
  have hden : ‖(2*Real.pi:ℂ)‖=2*Real.pi := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hden]
  calc
    _≤(Real.exp (c*T)/(2*Real.pi))*(B*Real.pi) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _=_ := by field_simp;ring

end RWZ.RetardedInverse
