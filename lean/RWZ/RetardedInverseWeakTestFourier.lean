import RWZ.RetardedInverseWeakSpacetime
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform Fourier majorants of GENERAL compact smooth spacetime tests.
This is the direct-test route; no tensor-density assertion is used. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable def temporalAngular (F : ℝ×ℝ → ℂ) (ξ X : ℝ) : ℂ :=
  angularFT (fun T : ℝ => F (T,X)) ξ

theorem temporalAngular_spatial_continuous {F : ℝ×ℝ → ℂ}
    (hF : Continuous F) (hFc : HasCompactSupport F) (ξ : ℝ) :
    Continuous (temporalAngular F ξ) := by
  have he : temporalAngular F ξ = fun X : ℝ => ∫ T : ℝ,
      Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*F (T,X) := funext (fun X => angularFT_integral _ ξ)
  rw [he]
  apply compact_integral_continuous (fun P => Complex.exp (-Complex.I*(ξ:ℂ)*(P.1:ℂ))*F P)
  · exact (by fun_prop : Continuous (fun P : ℝ×ℝ => Complex.exp (-Complex.I*(ξ:ℂ)*(P.1:ℂ)))).mul hF
  · exact hFc.mul_left

theorem temporalAngular_joint_measurable {F : ℝ×ℝ → ℂ}
    (hF : Continuous F) (hFc : HasCompactSupport F) :
    Measurable (Function.uncurry (temporalAngular F)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun X => angularFT_continuous
      ((hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (compact_slice F hFc X)))
    (fun ξ => (temporalAngular_spatial_continuous hF hFc ξ).measurable)

theorem temporal_second_slice {F : ℝ×ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (X : ℝ) :
    deriv (deriv (fun T : ℝ => F (T,X))) =
      (fun T => partialTest (partialTest F (1,0)) (1,0) (T,X)) := by
  have he : deriv (fun T : ℝ => F (T,X)) = fun T => partialTest F (1,0) (T,X) :=
    funext (fun T => (slice_temporal_hasDeriv hF T X).deriv)
  rw [he]
  exact funext (fun T => (slice_temporal_hasDeriv (partialTest_smooth hF (1,0)) T X).deriv)

/-- Derived uniform decay and compact spatial localization of the transform. -/
theorem temporalAngular_uniform {F : ℝ×ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∃ C : ℝ, 0≤C ∧ ∃ K : Set ℝ, IsCompact K ∧ ∀ ξ X : ℝ,
      ‖temporalAngular F ξ X‖ ≤ C/(1+ξ^2)*(K.indicator (fun _ => (1:ℝ)) X) := by
  let F2 := partialTest (partialTest F (1,0)) (1,0)
  have hF2 := partialTest_smooth (partialTest_smooth hF (1,0)) (1,0)
  have hFc2 := partialTest_compact (partialTest_compact hFc (1,0)) (1,0)
  let G : ℝ×ℝ → ℂ := fun P => F P - F2 P
  have hG : Continuous G := hF.continuous.sub hF2.continuous
  have hGc : HasCompactSupport G := by
    simpa only [G,sub_eq_add_neg] using hFc.add hFc2.neg'
  obtain ⟨b,hib,hb⟩ := compact_time_majorant G hG hGc
  let C := ∫ T : ℝ, b T
  have hC : 0≤C := integral_nonneg (fun T => (norm_nonneg (G (T,0))).trans (hb T 0))
  let K := Prod.snd '' tsupport F
  refine ⟨C,hC,K,hFc.isCompact.image continuous_snd,?_⟩
  intro ξ X
  have hf : ContDiff ℝ 2 (fun T : ℝ => F (T,X)) :=
    (contDiff_infty.mp (hF.comp (contDiff_id.prodMk contDiff_const))) 2
  have hi : Integrable (fun T : ℝ => G (T,X)) :=
    (hG.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (compact_slice G hGc X)
  have hn : (∫ T : ℝ, ‖G (T,X)‖) ≤ C := integral_mono hi.norm hib (fun T => hb T X)
  by_cases hX : X ∈ K
  · simp only [indicator_of_mem hX,mul_one]
    have ht := angularFT_decay hf (compact_slice F hFc X) ξ
    rw [temporal_second_slice hF X] at ht
    exact ht.trans (div_le_div_of_nonneg_right hn (by positivity))
  · have hz : (fun T : ℝ => F (T,X)) = 0 := by
      funext T
      by_contra hT
      exact hX ⟨(T,X),subset_tsupport F hT,rfl⟩
    simp only [temporalAngular,hz,indicator_of_not_mem hX,mul_zero]
    rw [angularFT_integral]
    simp only [Pi.zero_apply,mul_zero,integral_zero,norm_zero,le_refl]

end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.temporalAngular_uniform
