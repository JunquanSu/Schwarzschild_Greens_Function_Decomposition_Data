import RWZ.FullOuterCornerExclusion
import RWZ.SpectralContourCompletionCircleRootGeometry
import RWZ.SpectralContourCompletionCornerGeometry

namespace RWZ.FullOuterCorner
open Real Complex Set Filter Metric ExteriorJost ActualFiniteSpectralContour
open SpectralContourCompletion PhysicalQNMZeros PhysicalQNM
open scoped Topology ComplexConjugate

/-- Actual full Green regularity throughout each closed lower corner
between the prescribed circle and rectangle. The index is derived from
physical spectral exhaustion and rectangle clearance, not supplied. -/
theorem actual_full_lower_outer_corner_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃N : ℕ,∀m : ℕ,N≤m → ∀σ : ℝ,σ=1 ∨ σ= -1 → ∀T X Y : ℝ,
      AnalyticOnNhd ℂ (integrand p ell hell σ T X Y) (outerCorner σ (-1) (goodRadius m)) := by
  obtain ⟨A,_,hW⟩ := strict_strip_sourceW_nonzero p ell hell (selected_good_circle_iff ell hell)
  obtain ⟨B,_,hRect⟩ := rectangle_actual_analytic p ell hell
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (good_radius_atTop.eventually_ge_atTop (max A B))
  refine ⟨N,?_⟩
  intro m hm σ hσ T X Y k hk
  obtain ⟨hb,_hx,hy0,hyR,hnorm⟩ := hk
  simp only [neg_one_mul] at hy0 hyR
  have hi : k.im≤0 := by linarith
  have hdepth : -goodRadius m≤k.im := by linarith
  have hlargeA : A≤goodRadius m := (le_max_left _ _).trans (hN m hm)
  have hlargeB : B≤goodRadius m := (le_max_right _ _).trans (hN m hm)
  by_cases hr : k.re=0
  · have he : k=(k.im:ℂ)*I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
    have hn : ‖k‖= -k.im := by
      have ht := congrArg norm he
      simpa only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hi] using ht
    have hbottom : k.im= -goodRadius m := by rw [hn] at hnorm;linarith
    exact hRect m σ k hσ hi hb (Or.inr hbottom) hlargeB T X Y
  · have hs : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
    have hp : 0<σ*k.re := lt_of_le_of_ne hb (mul_ne_zero hs hr).symm
    have hw := hW m σ k hσ hi hp hdepth hnorm hlargeA
    exact actual_integrand_analytic p ell hell hσ T X Y (Or.inr (Or.inl ⟨hp,hw⟩))

end RWZ.FullOuterCorner
