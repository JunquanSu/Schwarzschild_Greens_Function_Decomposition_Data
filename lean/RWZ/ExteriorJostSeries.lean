import RWZ.ExteriorJostKernel

/-! Ordered complex-potential iterates. The factorial estimate is derived
from the actual cumulative norm mass moment; no smallness hypothesis. -/
namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

/-- Both the actual iterate bound and the norm-integral bound for its next
step. Only the one-sided support and the cumulative-mass FTC identity
supply the factorial; no iterate estimate is a premise. -/
theorem factorial_control {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    ∀ n : ℕ,
      (∀ X, ‖term W s n X‖ ≤
        (pastMass W X)^n/(‖s‖^n*(n.factorial:ℝ))) ∧
      (∀ X, (∫ u, ‖complexHorizonKernel s X u*(W u:ℂ)*term W s n u‖) ≤
        (pastMass W X)^(n+1)/(‖s‖^(n+1)*((n+1).factorial:ℝ))) := by
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hstep (n : ℕ)
      (ih : ∀ u, ‖term W s n u‖ ≤
        (pastMass W u)^n/(‖s‖^n*(n.factorial:ℝ))) (X : ℝ) :
      (∫ u, ‖complexHorizonKernel s X u*(W u:ℂ)*term W s n u‖) ≤
        (pastMass W X)^(n+1)/(‖s‖^(n+1)*((n+1).factorial:ℝ)) := by
    have hi := term_integrable hs hs0 hW n X
    have he : (∫ u in Iic X,
        ‖complexHorizonKernel s X u*(W u:ℂ)*term W s n u‖) =
        ∫ u, ‖complexHorizonKernel s X u*(W u:ℂ)*term W s n u‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
        rw [complex_horizon_kernel_right s (le_of_lt (lt_of_not_ge hu))]
        simp)
    rw [←he]
    calc
      _ ≤ ∫ u in Iic X, (‖W u‖ * (pastMass W u)^n)/(‖s‖^(n+1)*(n.factorial:ℝ)) := by
        apply integral_mono_ae hi.norm.integrableOn
          ((moment_integrable hW hc n).div_const _).integrableOn
        filter_upwards [] with u
        rw [norm_mul,norm_mul]
        calc
          _ ≤ ((1/‖s‖)*‖W u‖)*
              ((pastMass W u)^n/(‖s‖^n*(n.factorial:ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hs hs0 X u) (norm_nonneg _))
              (ih u) (norm_nonneg _) (by positivity)
          _ = _ := by
            simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
            ring
      _ = _ := by
        rw [integral_div,moment hW hc n X,Nat.factorial_succ]
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
  have hb : ∀ n X, ‖term W s n X‖ ≤
      (pastMass W X)^n/(‖s‖^n*(n.factorial:ℝ)) := by
    intro n
    induction n with
    | zero => intro X; simp [term]
    | succ n ih =>
      intro X
      exact (norm_integral_le_integral_norm _).trans (hstep n ih X)
  exact fun n => ⟨hb n,hstep n (hb n)⟩

theorem term_factorial_bound {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W)
    (n : ℕ) (X : ℝ) :
    ‖term W s n X‖ ≤ (pastMass W X/‖s‖)^n/(n.factorial:ℝ) := by
  simpa only [div_pow,div_div] using (factorial_control hs hs0 hW hc n).1 X

theorem term_uniform_bound {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W)
    (n : ℕ) (X : ℝ) :
    ‖term W s n X‖ ≤ (mass W/‖s‖)^n/(n.factorial:ℝ) := by
  apply (term_factorial_bound hs hs0 hW hc n X).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (div_nonneg (partial_nonneg W X) (norm_nonneg _))
    (div_le_div_of_nonneg_right (partial_le hW X) (norm_nonneg _)) n

theorem exp_hasSum (a : ℝ) :
    HasSum (fun n : ℕ => a^n/(n.factorial:ℝ)) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ a

noncomputable def envelope (W : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  ∑' n, term W z n x

theorem envelope_control {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) :
    Continuous (envelope W s) ∧
      ∀ X, ‖envelope W s X‖ ≤ Real.exp (pastMass W X/‖s‖) := by
  refine ⟨continuous_tsum (fun n => (term_control hs hs0 hW n).1)
    (Real.summable_pow_div_factorial (mass W/‖s‖))
    (fun n X => term_uniform_bound hs hs0 hW hc n X), ?_⟩
  intro X
  exact tsum_of_norm_bounded (exp_hasSum (pastMass W X/‖s‖))
    (fun n => term_factorial_bound hs hs0 hW hc n X)

theorem envelope_summable {s : ℂ} {W : ℝ → ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    Summable (fun n => term W s n X) :=
  Summable.of_norm_bounded _ (Real.summable_pow_div_factorial (pastMass W X/‖s‖))
    (fun n => term_factorial_bound hs hs0 hW hc n X)

end RWZ.ExteriorJost
