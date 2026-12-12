import RWZ.PhysicalFrobeniusHorizonResidue
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.ODE.PicardLindelof

/-! F5 actual ordered-integral propagator. READY81/98 imports are read-only.
The construction is reusable for continuous linear systems; no propagator
existence, frequency regularity or residue identity is a premise. -/
namespace RWZ
open Set MeasureTheory Filter intervalIntegral
open scoped Topology Interval
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def propagationTerm (A : ℝ → E →L[ℂ] E) : ℕ → ℝ → E →L[ℂ] E
  | 0, _ => ContinuousLinearMap.id ℂ E
  | n+1, t => ∫ u in (0:ℝ)..t, (A u).comp (propagationTerm A n u)

theorem propagation_term_continuous {A : ℝ → E →L[ℂ] E} (hA : Continuous A) :
    ∀ n, Continuous (propagationTerm A n) := by
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun u => (A u).comp (propagationTerm A n u)) := hA.clm_comp ih
    exact continuous_iff_continuousAt.mpr (fun t =>
      (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)

theorem propagation_term_derivative {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (n : ℕ) (t : ℝ) :
    HasDerivAt (propagationTerm A (n+1)) ((A t).comp (propagationTerm A n t)) t := by
  exact ((hA.clm_comp (propagation_term_continuous hA n)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem propagation_term_zero (A : ℝ → E →L[ℂ] E) (n : ℕ) :
    propagationTerm A (n+1) 0 = 0 := by simp [propagationTerm]

/-- The ordered simplex supplies the factorial at arbitrary finite length. -/
theorem propagation_term_bound {A : ℝ → E →L[ℂ] E} (hA : Continuous A)
    {K T : ℝ} (hK : 0 ≤ K) (hbound : ∀ u ∈ uIcc 0 T, ‖A u‖ ≤ K) :
    ∀ n t, t ∈ uIcc 0 T → ‖propagationTerm A n t‖ ≤ (K*|t|)^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero => intro t ht; simpa [propagationTerm] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
  | succ n ih =>
    intro t ht
    rw [propagationTerm,norm_integral_eq_norm_integral_uIoc]
    calc
      _ ≤ ∫ u in Ι (0:ℝ) t, K*((K*|u|)^n/(n.factorial:ℝ)) := by
        apply norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have huT : u ∈ uIcc 0 T := (uIcc_subset_uIcc (left_mem_uIcc) ht) (Ioc_subset_Icc_self hu)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hbound u huT) (ih u huT) (norm_nonneg _) hK)
      _ = _ := by
        simp_rw [mul_pow,div_eq_mul_inv,mul_assoc,MeasureTheory.integral_const_mul,
          MeasureTheory.integral_mul_const,show (fun u : ℝ => |u|^n) = (fun u => |u-0|^n) by simp,
          integral_pow_abs_sub_uIoc,sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
          pow_succ',mul_inv,mul_assoc]
        ring

theorem propagation_terms_summable {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t : ℝ) :
    Summable (fun n => ‖propagationTerm A n t‖) := by
  obtain ⟨K,hK⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := t)).bddAbove_image hA.norm.continuousOn
  let B := max 0 K
  have hb : ∀ u ∈ uIcc 0 t, ‖A u‖ ≤ B := by
    intro u hu
    exact (hK ⟨u,hu,rfl⟩).trans (le_max_right _ _)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => propagation_term_bound hA (le_max_left _ _) hb n t right_mem_uIcc)
    (Real.summable_pow_div_factorial (B*|t|))

noncomputable def propagationSeries (A : ℝ → E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ∑' n, propagationTerm A n t

theorem propagation_series_initial (A : ℝ → E →L[ℂ] E) :
    propagationSeries A 0 = ContinuousLinearMap.id ℂ E := by
  rw [propagationSeries,tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact propagation_term_zero A m

theorem propagation_series_split {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t : ℝ) :
    propagationSeries A t = ContinuousLinearMap.id ℂ E+∑' n, propagationTerm A (n+1) t :=
  (propagation_terms_summable hA t).of_norm.tsum_eq_zero_add

end RWZ
