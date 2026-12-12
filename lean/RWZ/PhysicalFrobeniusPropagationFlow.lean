import RWZ.PhysicalFrobeniusPropagationSeries
import Mathlib.Analysis.Calculus.SmoothSeries

namespace RWZ
open Set MeasureTheory Filter intervalIntegral
open scoped Topology Interval
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem propagation_series_derivative {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (propagationSeries A) ((A t).comp (propagationSeries A t)) t := by
  let T := |t|+1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -T) (b := T)).bddAbove_image hA.norm.continuousOn
  let B := max 0 K
  have hB : 0 ≤ B := le_max_left _ _
  have hb : ∀ u ∈ Icc (-T) T, ‖A u‖ ≤ B := by
    intro u hu
    exact (hK ⟨u,hu,rfl⟩).trans (le_max_right _ _)
  have hseg (u : ℝ) (hu : u ∈ Icc (-T) T) : uIcc 0 u ⊆ Icc (-T) T :=
    uIcc_subset_Icc (by exact ⟨by linarith,hT.le⟩) hu
  have hterm (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-T) T) :
      ‖propagationTerm A n u‖ ≤ (B*T)^n/(n.factorial:ℝ) := by
    have h := propagation_term_bound hA hB (fun v hv => hb v (hseg u hu hv)) n u right_mem_uIcc
    apply h.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hB) n
  have hsum := (Real.summable_pow_div_factorial (B*T)).mul_left B
  have hd := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo
    (fun n u _ => propagation_term_derivative hA n u)
    (fun n u hu => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hb u ⟨hu.1.le,hu.2.le⟩) (hterm n u ⟨hu.1.le,hu.2.le⟩) (norm_nonneg _) hB))
    (show (0:ℝ) ∈ Ioo (-T) T by constructor <;> linarith)
    (show Summable (fun n => propagationTerm A (n+1) 0) by simp only [propagation_term_zero]; exact summable_zero)
    (show t ∈ Ioo (-T) T by dsimp [T]; constructor <;> linarith [le_abs_self t,neg_abs_le t])
  have hc := (ContinuousLinearMap.compL ℂ E E E (A t)).map_tsum (propagation_terms_summable hA t).of_norm
  have heq : propagationSeries A = fun u => ContinuousLinearMap.id ℂ E+∑' n, propagationTerm A (n+1) u :=
    funext (propagation_series_split hA)
  have hh := hd.const_add (ContinuousLinearMap.id ℂ E)
  have hcomp : (A t).comp (propagationSeries A t) = ∑' n, (A t).comp (propagationTerm A n t) := hc
  rw [←hcomp] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (fun u => congrFun heq u))

/-- Exact complex-linear action on any initial state, with no postulated
solution. All finite times are included in the Peano-Baker construction. -/
theorem propagation_action_derivative {A : ℝ → E →L[ℂ] E} (hA : Continuous A) (v : E) (t : ℝ) :
    HasDerivAt (fun u => propagationSeries A u v) (A t (propagationSeries A t v)) t := by
  exact (((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).hasFDerivAt (x := propagationSeries A t)).comp_hasDerivAt t
    (propagation_series_derivative hA t)

end RWZ
