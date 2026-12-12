import RWZ.SpectralContourRemovalFrequency

namespace RWZ.SpectralContourRemoval
open Set Filter Metric Complex Finset ExteriorJost ActualFiniteSpectralContour
open scoped Topology BigOperators

def bankRegion {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (σ : ℝ) : Set ℂ :=
  {k | k∈outerBox P.R c ∧ k∉originBox P.ε ∧ 0≤σ*k.re}

noncomputable def bankPoles {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (σ : ℝ) : Finset ℂ := by
  classical
  exact P.F.filter (fun k=>0≤σ*k.re)

theorem outside_origin_ne_zero {ε : ℝ} (hε : 0<ε) {k : ℂ}
    (hk : k∉originBox ε) : k≠0 := by
  intro h
  subst k
  exact hk (by simp [originBox,hε])

/-- Actual finite source-pole data, including cut-axis exceptional
centers. The required meromorphy is derived, not a field of the plan. -/
theorem actual_pole_set_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {c σ : ℝ} (P : ContourPlan ell hell c) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    ∀ a∈bankPoles P σ,MeromorphicAt (integrand p ell hell σ T X Y) a := by
  classical
  intro a ha
  have hh := Finset.mem_filter.mp ha
  have he := (P.exact_set a).mp hh.1
  exact actual_closed_bank_meromorphic p ell hell hσ T X Y hh.2
    (outside_origin_ne_zero P.ε_pos he.2.1)

/-- On the complete finite physical bank region, subtraction of the
explicit finite principal parts has ONE analytic filled residual. Source
regularity, all pole germs and all coefficients come from actual kernels. -/
theorem actual_plan_principal_removal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {c σ : ℝ} (P : ContourPlan ell hell c) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g (bankRegion P σ) ∧
      ∀ k : ℂ,k∉bankPoles P σ → g k=integrand p ell hell σ T X Y k-
        ∑ a∈bankPoles P σ,principalAt (integrand p ell hell σ T X Y) (bankPoles P σ)
          (actual_pole_set_meromorphic p ell hell P hσ T X Y) a k := by
  classical
  apply finite_meromorphic_removal _ _ _ (actual_pole_set_meromorphic p ell hell P hσ T X Y)
  intro k hk hn
  have hF : k∉P.F := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨h,hk.2.2⟩)
  exact actual_integrand_analytic p ell hell hσ T X Y
    (actual_regular_off_finite_set ell hell P.exact_set p hσ hk.2.2 hk.1 hk.2.1 hF)

/-- Physical-only automatic-plan facade, with arbitrarily large finite
requested radius. This is a finite analytic subtraction theorem, not an
infinite-radius or frequency-origin limit. -/
theorem actual_finite_principal_removal (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (M : ℝ) :
    ∃ P : ContourPlan ell hell c,M<P.R ∧
      ∀ (p : Parity) (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ),
        ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g (bankRegion P σ) ∧
          ∀ k : ℂ,k∉bankPoles P σ → g k=integrand p ell hell σ T X Y k-
            ∑ a∈bankPoles P σ,principalAt (integrand p ell hell σ T X Y) (bankPoles P σ)
              (actual_pole_set_meromorphic p ell hell P hσ T X Y) a k := by
  obtain ⟨P,hR⟩ := actual_contour_plan_exists ell hell c hc M
  exact ⟨P,hR,fun p σ hσ T X Y=>actual_plan_principal_removal p ell hell P hσ T X Y⟩

end RWZ.SpectralContourRemoval
