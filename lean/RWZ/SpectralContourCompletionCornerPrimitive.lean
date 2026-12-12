import RWZ.SpectralContourCompletionCornerGeometry
import RWZ.SpecialFrequencyStrengthContourPrimitive

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

theorem anchored_star_thickening {a : ℂ} {K : Set ℂ} (hK : StarConvex ℝ a K) (δ : ℝ) :
    StarConvex ℝ a (thickening δ K) := by
  intro y hy u v hu hv huv
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hy
  have hv1 : v≤1 := by linarith
  apply mem_thickening_iff.mpr
  refine ⟨u•a+v•z,hK hz hu hv huv,?_⟩
  rw [dist_eq_norm]
  have he : (u•a+v•y)-(u•a+v•z)=v•(y-z) := by simp only [add_sub_add_left_eq_sub,smul_sub]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv1).trans_lt (by simpa only [dist_eq_norm] using hd)

noncomputable def cornerPrimitive (f : ℂ→ℂ) (σ η R : ℝ) : ℂ→ℂ :=
  strengthContourPrimitive f (cornerAnchor σ η R)

/-- Compactness and actual corner-star geometry produce an OPEN
star-shaped analytic neighborhood; no path equality is assumed. -/
theorem corner_primitive_derivative {f : ℂ→ℂ} {σ η R : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (ha : AnalyticOnNhd ℂ f (outerCorner σ η R)) :
    ∀z∈outerCorner σ η R,HasDerivAt (cornerPrimitive f σ η R) (f z) z := by
  let O := {z : ℂ | AnalyticAt ℂ f z}
  have hO : IsOpen O := isOpen_analyticAt ℂ f
  obtain ⟨δ,hδ,hδO⟩ := (outer_corner_compact hσ hη).exists_thickening_subset_open hO ha
  let S := thickening δ (outerCorner σ η R)
  have hS : IsOpen S := isOpen_thickening
  have hstar : StarConvex ℝ (cornerAnchor σ η R) S :=
    anchored_star_thickening (outer_corner_star hσ hη) δ
  have hAS : AnalyticOnNhd ℂ f S := hδO
  intro z hz
  exact strength_contour_construct_primitive hS hstar
    (fun w hw=>(hAS w hw).differentiableAt.hasDerivAt) hAS.deriv.continuousOn
    (self_subset_thickening hδ _ hz)

theorem corner_curve_FTC {f : ℂ→ℂ} {σ η R : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (ha : AnalyticOnNhd ℂ f (outerCorner σ η R))
    (γ γ' : ℝ→ℂ) (hγ : Continuous γ) (hγ' : Continuous γ')
    (hD : ∀t,HasDerivAt γ (γ' t) t) (a b : ℝ)
    (hK : ∀t∈uIcc a b,γ t∈outerCorner σ η R) :
    IntervalIntegrable (fun t=>γ' t•f (γ t)) volume a b ∧
      (∫t in a..b,γ' t•f (γ t))=
        cornerPrimitive f σ η R (γ b)-cornerPrimitive f σ η R (γ a) := by
  have hc : ContinuousOn (fun t=>f (γ t)) (uIcc a b) := by
    intro t ht
    exact ((ha _ (hK t ht)).continuousAt.comp hγ.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun t=>γ' t•f (γ t)) volume a b :=
    (hγ'.continuousOn.smul hc).intervalIntegrable
  refine ⟨hint,?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
  intro t ht
  exact (corner_primitive_derivative hσ hη ha _ (hK t ht)).scomp t (hD t)

end RWZ.SpectralContourCompletion
