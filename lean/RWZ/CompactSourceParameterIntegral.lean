import RWZ.RetardedInverseWeakCompactTest
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Fixed compact-interval parameter primitives. This narrow local instrument
uses actual compact derivative bounds; no desired integral regularity input. -/
namespace RWZ.CompactSourceParameter
open Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def unitMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ℝ×ℝ)×ℝ → E) (P : ℝ×ℝ) : E :=
  ∫ t in Icc (0:ℝ) 1, F (P,t)

theorem unitMean_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (ℝ×ℝ)×ℝ → E} (hF : Continuous F) : Continuous (unitMean F) :=
  continuous_parametric_integral_of_continuous (f := fun P t => F (P,t)) hF isCompact_Icc

noncomputable def parameterDifferential (F : (ℝ×ℝ)×ℝ → ℂ) (P : ℝ×ℝ) (t : ℝ) :
    (ℝ×ℝ) →L[ℝ] ℂ :=
  (fderiv ℝ F (P,t)).comp (ContinuousLinearMap.inl ℝ (ℝ×ℝ) ℝ)

theorem parameterDifferential_continuous {F : (ℝ×ℝ)×ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) : Continuous (fun Q : (ℝ×ℝ)×ℝ => parameterDifferential F Q.1 Q.2) := by
  have hc := hF.continuous_fderiv (by norm_num)
  unfold parameterDifferential
  fun_prop

theorem parameterDifferential_hasFDeriv {F : (ℝ×ℝ)×ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (P : ℝ×ℝ) (t : ℝ) :
    HasFDerivAt (fun Q : ℝ×ℝ => F (Q,t)) (parameterDifferential F P t) P := by
  exact ((hF.differentiable (by norm_num) (P,t)).hasFDerivAt).comp P
    (hasFDerivAt_prodMk_left P t)

theorem unitMean_hasFDeriv {F : (ℝ×ℝ)×ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (P : ℝ×ℝ) :
    HasFDerivAt (unitMean F)
      (∫ t in Icc (0:ℝ) 1, parameterDifferential F P t) P := by
  have hc := parameterDifferential_continuous hF
  have hK : IsCompact (closedBall P 1 ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall P 1).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc.norm.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun Q t => F (Q,t))
    (F' := parameterDifferential F) (bound := fun _ => M) (by norm_num : (0:ℝ)<1)
  · exact Eventually.of_forall (fun Q =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall (fun t ht Q hQ => hM ⟨(Q,t),⟨mem_closedBall.mpr (mem_ball.mp hQ).le,ht⟩,rfl⟩)
  · exact integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  · exact Eventually.of_forall (fun t Q _ => parameterDifferential_hasFDeriv hF Q t)

theorem unitMean_C1 {F : (ℝ×ℝ)×ℝ → ℂ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (unitMean F) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun P => ∫ t in Icc (0:ℝ) 1, parameterDifferential F P t,?_,unitMean_hasFDeriv hF⟩
  exact unitMean_continuous (parameterDifferential_continuous hF)

theorem unitMean_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ℝ×ℝ)×ℝ → E) (P : ℝ×ℝ) :
    unitMean F P = ∫ t in (0:ℝ)..1, F (P,t) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact integral_Icc_eq_integral_Ioc

end RWZ.CompactSourceParameter
#print axioms RWZ.CompactSourceParameter.unitMean_C1
