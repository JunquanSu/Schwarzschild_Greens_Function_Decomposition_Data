import RWZ.RetardedInverseWeakFrequency
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Narrow compact-spacetime integral adapters for temporal transforms.
Every integrability/differentiation bound is derived from compact support. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory
open scoped Topology ContDiff

theorem compact_slice (F : ℝ×ℝ → ℂ) (hFc : HasCompactSupport F) (X : ℝ) :
    HasCompactSupport (fun T : ℝ => F (T,X)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hFc.isCompact.image continuous_fst)
  intro T hT
  exact ⟨(T,X),subset_tsupport F hT,rfl⟩

/-- A compact spacetime function has an integrable time majorant UNIFORM in X. -/
theorem compact_time_majorant (F : ℝ×ℝ → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ T X : ℝ, ‖F (T,X)‖ ≤ b T := by
  let K := Prod.fst '' tsupport F
  have hK : IsCompact K := hFc.isCompact.image continuous_fst
  obtain ⟨M,hM⟩ := (hFc.isCompact_range hF).bddAbove_image continuous_norm.continuousOn
  let C := max M 0
  have hC : 0≤C := le_max_right _ _
  have hb (P : ℝ×ℝ) : ‖F P‖≤C := (hM ⟨F P,⟨P,rfl⟩,rfl⟩).trans (le_max_left _ _)
  refine ⟨K.indicator (fun _ => C),?_,?_⟩
  · exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr hK.measure_lt_top))
  · intro T X
    by_cases hT : T ∈ K
    · simpa only [indicator_of_mem hT] using hb (T,X)
    · have hz : F (T,X)=0 := by
        by_contra hn
        exact hT ⟨(T,X),subset_tsupport F hn,rfl⟩
      simp only [indicator_of_not_mem hT,hz,norm_zero,le_refl]

theorem compact_integral_continuous (F : ℝ×ℝ → ℂ)
    (hF : Continuous F) (hFc : HasCompactSupport F) :
    Continuous (fun X : ℝ => ∫ T : ℝ, F (T,X)) := by
  obtain ⟨b,hib,hb⟩ := compact_time_majorant F hF hFc
  apply continuous_of_dominated (bound := b)
  · intro X
    exact (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro X
    exact Eventually.of_forall (fun T => hb T X)
  · exact hib
  · exact Eventually.of_forall (fun T => hF.comp (continuous_const.prodMk continuous_id))

theorem compact_integral_compact (F : ℝ×ℝ → ℂ) (hFc : HasCompactSupport F) :
    HasCompactSupport (fun X : ℝ => ∫ T : ℝ, F (T,X)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hFc.isCompact.image continuous_snd)
  intro X hX
  by_contra hn
  have hz : ∀ T : ℝ, F (T,X)=0 := by
    intro T
    by_contra hT
    exact hn ⟨(T,X),subset_tsupport F hT,rfl⟩
  exact hX (by simp only [hz,integral_zero])

/-- Differentiate the time integral in X using a derived uniform time bound. -/
theorem compact_integral_hasDeriv (F F' : ℝ×ℝ → ℂ)
    (hF : Continuous F) (hFc : HasCompactSupport F)
    (hF' : Continuous F') (hF'c : HasCompactSupport F')
    (hd : ∀ T X : ℝ, HasDerivAt (fun x : ℝ => F (T,x)) (F' (T,X)) X) (X : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ T : ℝ, F (T,x)) (∫ T : ℝ, F' (T,X)) X := by
  obtain ⟨b,hib,hb⟩ := compact_time_majorant F' hF' hF'c
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x T : ℝ => F (T,x)) (F' := fun x T : ℝ => F' (T,x))
    (x₀ := X) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall (fun x : ℝ =>
      (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
    ((hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (compact_slice F hFc X))
    (hF'.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall (fun T x _ => hb T x)) hib
    (Eventually.of_forall (fun T x _ => hd T x))).2

/-- Two spatial differentiations and compact support of a time integral. -/
theorem compact_integral_C2 (F F1 F2 : ℝ×ℝ → ℂ)
    (hF : Continuous F) (hFc : HasCompactSupport F)
    (hF1 : Continuous F1) (hF1c : HasCompactSupport F1)
    (hF2 : Continuous F2) (hF2c : HasCompactSupport F2)
    (hd : ∀ T X : ℝ, HasDerivAt (fun x : ℝ => F (T,x)) (F1 (T,X)) X)
    (hd1 : ∀ T X : ℝ, HasDerivAt (fun x : ℝ => F1 (T,x)) (F2 (T,X)) X) :
    ContDiff ℝ 2 (fun X : ℝ => ∫ T : ℝ, F (T,X)) ∧
    HasCompactSupport (fun X : ℝ => ∫ T : ℝ, F (T,X)) ∧
    deriv (fun X : ℝ => ∫ T : ℝ, F (T,X)) = (fun X : ℝ => ∫ T : ℝ, F1 (T,X)) ∧
    deriv (deriv (fun X : ℝ => ∫ T : ℝ, F (T,X))) = (fun X : ℝ => ∫ T : ℝ, F2 (T,X)) := by
  have h1 := compact_integral_hasDeriv F F1 hF hFc hF1 hF1c hd
  have h2 := compact_integral_hasDeriv F1 F2 hF1 hF1c hF2 hF2c hd1
  have e1 := funext (fun X => (h1 X).deriv)
  have e2 := funext (fun X => (h2 X).deriv)
  refine ⟨?_,compact_integral_compact F hFc,e1,?_⟩
  · rw [show (2 : WithTop ℕ∞)=1+1 by norm_num]
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun X => (h1 X).differentiableAt,by simp,?_⟩
    rw [e1]
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun X => (h2 X).differentiableAt,?_⟩
    rw [e2]
    exact compact_integral_continuous F2 hF2 hF2c
  · rw [e1,e2]

noncomputable def partialTest (φ : ℝ×ℝ → ℂ) (v : ℝ×ℝ) (P : ℝ×ℝ) : ℂ :=
  fderiv ℝ φ P v

theorem partialTest_smooth {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (v : ℝ×ℝ) :
    ContDiff ℝ ∞ (partialTest φ v) := by
  exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialTest_compact {φ : ℝ×ℝ → ℂ} (hφc : HasCompactSupport φ) (v : ℝ×ℝ) :
    HasCompactSupport (partialTest φ v) := hφc.fderiv_apply ℝ v

theorem slice_spatial_hasDeriv {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (T X : ℝ) :
    HasDerivAt (fun x : ℝ => φ (T,x)) (partialTest φ (0,1) (T,X)) X := by
  exact ((hφ.differentiable (by simp) (T,X)).hasFDerivAt).comp_hasDerivAt X
    ((hasDerivAt_const X T).prodMk (hasDerivAt_id X))

theorem slice_temporal_hasDeriv {φ : ℝ×ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (T X : ℝ) :
    HasDerivAt (fun t : ℝ => φ (t,X)) (partialTest φ (1,0) (T,X)) T := by
  exact ((hφ.differentiable (by simp) (T,X)).hasFDerivAt).comp_hasDerivAt T
    ((hasDerivAt_id T).prodMk (hasDerivAt_const T X))


end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.compact_integral_hasDeriv
