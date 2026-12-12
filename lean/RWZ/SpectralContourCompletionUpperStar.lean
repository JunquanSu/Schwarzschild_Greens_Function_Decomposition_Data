import RWZ.SpectralContourCompletionUpperBoundary
import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.MetricSpace.Thickening

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex
open scoped Topology

noncomputable def upperStar (K : Set ℂ) : Set ℂ :=
  (fun q : ℝ × ℂ => I+(q.1:ℂ)*(q.2-I)) '' (Icc (0:ℝ) 1 ×ˢ K)

theorem upper_star_compact {K : Set ℂ} (hK : IsCompact K) : IsCompact (upperStar K) :=
  (isCompact_Icc.prod hK).image (by fun_prop)

theorem subset_upper_star (K : Set ℂ) : K⊆upperStar K := by
  intro z hz
  refine ⟨(1,z),⟨by simp,hz⟩,?_⟩
  simp

theorem upper_star_starconvex (K : Set ℂ) : StarConvex ℝ I (upperStar K) := by
  rintro y ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩ a b ha hb hab
  have hb1 : b≤1 := by linarith
  have hbt : b*t≤1 := (mul_le_mul_of_nonneg_left ht.2 hb).trans (by simpa using hb1)
  refine ⟨(b*t,z),⟨⟨mul_nonneg hb ht.1,hbt⟩,hz⟩,?_⟩
  simp only [Complex.real_smul,Complex.ofReal_mul]
  have hc : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  linear_combination -I*hc

theorem upper_star_closed_nonzero {K : Set ℂ}
    (hK : ∀ z∈K,0≤z.im ∧ z≠0) :
    ∀ z∈upperStar K,0≤z.im ∧ z≠0 := by
  rintro z ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
  have hwi := (hK w hw).1
  have hw0 := (hK w hw).2
  have hprod : 0≤t*w.im := mul_nonneg ht.1 hwi
  have him : (I+(t:ℂ)*(w-I)).im=1-t+t*w.im := by
    simp [Complex.add_im,Complex.mul_im,Complex.sub_im]
    ring
  refine ⟨by rw [him];linarith [ht.2],?_⟩
  intro he
  have hz := congrArg Complex.im he
  rw [him] at hz
  simp only [Complex.zero_im] at hz
  have ht1 : t=1 := by linarith [ht.2]
  subst t
  exact hw0 (by simpa using he)

theorem starconvex_thickening {K : Set ℂ} (hK : StarConvex ℝ I K) (δ : ℝ) :
    StarConvex ℝ I (thickening δ K) := by
  intro y hy a b ha hb hab
  obtain ⟨z,hz,hdy⟩ := mem_thickening_iff.mp hy
  have hb1 : b≤1 := by linarith
  apply mem_thickening_iff.mpr
  refine ⟨a•I+b•z,hK hz ha hb hab,?_⟩
  rw [dist_eq_norm]
  have he : (a•I+b•y)-(a•I+b•z)=b•(y-z) := by
    simp only [add_sub_add_left_eq_sub,smul_sub]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  calc
    _ ≤ ‖y-z‖ := mul_le_of_le_one_left (norm_nonneg _) hb1
    _ < δ := by simpa only [dist_eq_norm] using hdy

/-- The actual upper trace has a derived open star-shaped analytic
neighborhood of the compact path star hull, including nonzero real
endpoints. No pole-free neighborhood is a caller premise. -/
theorem actual_upper_star_buffer (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : ∀ z∈K,0≤z.im ∧ z≠0) :
    ∃ S : Set ℂ,IsOpen S ∧ StarConvex ℝ I S ∧ K⊆S ∧
      AnalyticOnNhd ℂ (upperIntegrand p ell hell T X Y) S := by
  let O := {z : ℂ | AnalyticAt ℂ (upperIntegrand p ell hell T X Y) z}
  have hO : IsOpen O := isOpen_analyticAt ℂ _
  have hsub : upperStar K⊆O := by
    intro z hz
    have hh := upper_star_closed_nonzero hKU z hz
    exact actual_upper_boundary_analytic p ell hell T X Y hh.1 hh.2
  obtain ⟨δ,hδ,hδO⟩ := (upper_star_compact hK).exists_thickening_subset_open hO hsub
  refine ⟨thickening δ (upperStar K),isOpen_thickening,
    starconvex_thickening (upper_star_starconvex K) δ,?_,?_⟩
  · exact (subset_upper_star K).trans (self_subset_thickening hδ _)
  · intro z hz
    exact hδO hz

end RWZ.SpectralContourCompletion
