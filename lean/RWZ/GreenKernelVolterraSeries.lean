import RWZ.GreenKernelVolterraMass
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace RWZ.GreenKernel.Volt
open Set Filter MeasureTheory
open scoped Topology

theorem term_integrand_integrable {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (n : ℕ) (X : ℝ) :
    Integrable (fun u => complexHorizonKernel s X u*(V u:ℂ)*complexHorizonTerm V s n u) :=
  ((complex_horizon_operator_control hs hs0
    (show 0 ≤ (potentialMass V/‖s‖)^n by
      have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
      positivity)
    hV (complex_horizon_term_control hs hs0 hV n).1
    (complex_horizon_term_control hs hs0 hV n).2).1 X).1

/-- Both the actual iterate bound and the norm-integral bound for its next
step. Only the one-sided support and the cumulative-mass FTC identity
supply the factorial; no iterate estimate is a premise. -/
theorem factorial_control {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    ∀ n : ℕ,
      (∀ X, ‖complexHorizonTerm V s n X‖ ≤
        (partialMass V X)^n/(‖s‖^n*(n.factorial:ℝ))) ∧
      (∀ X, (∫ u, ‖complexHorizonKernel s X u*(V u:ℂ)*complexHorizonTerm V s n u‖) ≤
        (partialMass V X)^(n+1)/(‖s‖^(n+1)*((n+1).factorial:ℝ))) := by
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hstep (n : ℕ)
      (ih : ∀ u, ‖complexHorizonTerm V s n u‖ ≤
        (partialMass V u)^n/(‖s‖^n*(n.factorial:ℝ))) (X : ℝ) :
      (∫ u, ‖complexHorizonKernel s X u*(V u:ℂ)*complexHorizonTerm V s n u‖) ≤
        (partialMass V X)^(n+1)/(‖s‖^(n+1)*((n+1).factorial:ℝ)) := by
    have hi := term_integrand_integrable hs hs0 hV n X
    have he : (∫ u in Iic X,
        ‖complexHorizonKernel s X u*(V u:ℂ)*complexHorizonTerm V s n u‖) =
        ∫ u, ‖complexHorizonKernel s X u*(V u:ℂ)*complexHorizonTerm V s n u‖ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
        rw [complex_horizon_kernel_right s (le_of_lt (lt_of_not_ge hu))]
        simp)
    rw [←he]
    calc
      _ ≤ ∫ u in Iic X, (|V u| * (partialMass V u)^n)/(‖s‖^(n+1)*(n.factorial:ℝ)) := by
        apply integral_mono_ae hi.norm.integrableOn
          ((massMoment_integrable hV hVc n).div_const _).integrableOn
        filter_upwards [] with u
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
        calc
          _ ≤ ((1/‖s‖)*|V u|)*
              ((partialMass V u)^n/(‖s‖^n*(n.factorial:ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hs hs0 X u) (abs_nonneg _))
              (ih u) (norm_nonneg _) (by positivity)
          _ = _ := by
            simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
            ring
      _ = _ := by
        rw [integral_div,massMoment hV hVc n X,Nat.factorial_succ]
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
  have hb : ∀ n X, ‖complexHorizonTerm V s n X‖ ≤
      (partialMass V X)^n/(‖s‖^n*(n.factorial:ℝ)) := by
    intro n
    induction n with
    | zero => intro X; simp [complexHorizonTerm]
    | succ n ih =>
      intro X
      exact (norm_integral_le_integral_norm _).trans (hstep n ih X)
  exact fun n => ⟨hb n,hstep n (hb n)⟩

theorem term_factorial_bound {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V)
    (n : ℕ) (X : ℝ) :
    ‖complexHorizonTerm V s n X‖ ≤ (partialMass V X/‖s‖)^n/(n.factorial:ℝ) := by
  simpa only [div_pow,div_div] using (factorial_control hs hs0 hV hVc n).1 X

theorem term_uniform_bound {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V)
    (n : ℕ) (X : ℝ) :
    ‖complexHorizonTerm V s n X‖ ≤ (potentialMass V/‖s‖)^n/(n.factorial:ℝ) := by
  apply (term_factorial_bound hs hs0 hV hVc n X).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (div_nonneg (partialMass_nonneg V X) (norm_nonneg _))
    (div_le_div_of_nonneg_right (partialMass_le hV X) (norm_nonneg _)) n

theorem exp_hasSum (a : ℝ) :
    HasSum (fun n : ℕ => a^n/(n.factorial:ℝ)) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ a

theorem envelope_control {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    Continuous (complexHorizonEnvelope V s) ∧
      ∀ X, ‖complexHorizonEnvelope V s X‖ ≤ Real.exp (partialMass V X/‖s‖) := by
  refine ⟨continuous_tsum (fun n => (complex_horizon_term_control hs hs0 hV n).1)
    (Real.summable_pow_div_factorial (potentialMass V/‖s‖))
    (fun n X => term_uniform_bound hs hs0 hV hVc n X), ?_⟩
  intro X
  exact tsum_of_norm_bounded (exp_hasSum (partialMass V X/‖s‖))
    (fun n => term_factorial_bound hs hs0 hV hVc n X)

theorem envelope_summable {s : ℂ} {V : ℝ → ℝ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) (X : ℝ) :
    Summable (fun n => complexHorizonTerm V s n X) :=
  Summable.of_norm_bounded _ (Real.summable_pow_div_factorial (partialMass V X/‖s‖))
    (fun n => term_factorial_bound hs hs0 hV hVc n X)

end RWZ.GreenKernel.Volt

#print axioms RWZ.GreenKernel.Volt.factorial_control
#print axioms RWZ.GreenKernel.Volt.envelope_control
