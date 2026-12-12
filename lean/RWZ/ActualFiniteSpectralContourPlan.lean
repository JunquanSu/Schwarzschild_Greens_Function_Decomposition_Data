import RWZ.ActualFiniteSpectralContourGeometry
import RWZ.ActualFiniteSpectralContourChoice
import RWZ.PhysicalContourGridMargin

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex Finset
open scoped Topology BigOperators

/-- A contour geometry produced from actual meromorphic/source-W data.
It contains no analytic, Cauchy, vanishing-loop or matching conclusion.
The finite set and geometry are common to ALL T,X,Y and both parities. -/
structure ContourPlan (ell : ℕ) (hell : 2≤ell) (c : ℝ) where
  R : ℝ
  ε : ℝ
  δ : ℝ
  R_pos : 0<R
  ε_pos : 0<ε
  ε_R : ε<R
  ε_c : ε<c
  ε_gamma : ε<darbouxGamma (multipoleL ell)
  gamma_R : darbouxGamma (multipoleL ell)<R
  δ_pos : 0<δ
  δ_R : δ<R-ε
  δ_c : δ<c-ε
  F : Finset ℂ
  exact_set : ∀ k : ℂ, k∈F ↔ k∈outerBox R c ∧ k∉originBox ε ∧ AllPossible ell hell k
  margin : ∀ k∈F, |k.re|≤R-δ ∧ -R+δ≤k.im ∧ k.im≤c-δ

/-- Actual nonvacuous contour choice: arbitrarily large finite R,
positive origin cutoff and automatic finite holes, with NO desired
holomorphy/nonzero-W/clearance/pole-classification hypothesis. -/
theorem actual_contour_plan_exists (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c) (M : ℝ) :
    ∃ P : ContourPlan ell hell c, M<P.R := by
  have hγ : 0<darbouxGamma (multipoleL ell) := special_gamma_positive (multipole_L_bound ell hell)
  let A := max M (max (c+1) (darbouxGamma (multipoleL ell)+1))
  obtain ⟨R,hR,ha,_,hgood⟩ := PhysicalContourRadii.actual_large_radius ell hell A
  have hMR : M<R := (le_max_left _ _).trans_lt ha
  have hγR : darbouxGamma (multipoleL ell)<R := by
    have h := (le_max_right M (max (c+1) (darbouxGamma (multipoleL ell)+1))).trans_lt ha
    have hg := le_max_right (c+1) (darbouxGamma (multipoleL ell)+1)
    linarith
  let cap := min c (min R (darbouxGamma (multipoleL ell)))/2
  have hcap : 0<cap := div_pos (lt_min hc (lt_min hR hγ)) (by norm_num)
  obtain ⟨ε,hε,hεcap,_⟩ := PhysicalContourRadii.actual_small_radius ell hell hcap
  have hεc : ε<c := by
    have h := min_le_left c (min R (darbouxGamma (multipoleL ell)))
    dsimp [cap] at hεcap
    linarith
  have hεR : ε<R := by
    have h := (min_le_right c (min R (darbouxGamma (multipoleL ell)))).trans
      (min_le_left R (darbouxGamma (multipoleL ell)))
    dsimp [cap] at hεcap
    linarith
  have hεγ : ε<darbouxGamma (multipoleL ell) := by
    have h := (min_le_right c (min R (darbouxGamma (multipoleL ell)))).trans
      (min_le_right R (darbouxGamma (multipoleL ell)))
    dsimp [cap] at hεcap
    linarith
  obtain ⟨F,hF⟩ := actual_finite_exclusion_set ell hell hε R c
  have hins := actual_finite_set_inside ell hell hR hc hgood hF
  obtain ⟨δ,hδ,hδcap,hmargin⟩ := PhysicalContourGrid.finite_outer_box_margin F.finite_toSet hεR hεc hins
  refine ⟨⟨R,ε,δ,hR,hε,hεR,hεc,hεγ,hγR,hδ,
    hδcap.trans_le (min_le_left _ _),hδcap.trans_le (min_le_right _ _),F,hF,hmargin⟩,hMR⟩

/-- The actual lower-bank/upper-bank Cauchy identity with the automatic
plan. In particular hF, all safe cells and every outer collar are now
DERIVED, not passed in as desired physical premises. -/
theorem actual_plan_bank_identity (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let x := xGrid P.ε P.R P.δ
    let y := yGrid P.ε P.R c P.δ
    let H := meshH (integrand p ell hell σ T X Y) σ x y
    let V := meshV (integrand p ell hell σ T X Y) σ x y
    (∑ i ∈ range 3, H i 5)-(∑ i ∈ range 3, H i 0)-
      ((σ:ℂ)*I)*(∑ j ∈ range 5, V 3 j)+
      ((σ:ℂ)*I)*(∑ j ∈ range 5, meshWeight P.F P.ε σ x y 0 j*V 0 j)+
      exclusionBoundary H V (meshWeight P.F P.ε σ x y) ((σ:ℂ)*I) 2 4=0 := by
  have hg := fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c
  have hw := fixed_grid_boundary_weights P.F P.ε_pos P.δ_pos P.δ_R P.δ_c P.margin hσ
  exact actual_masked_bank_identity ell hell P.exact_set p hσ T X Y
    (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) 2 4 hg.1 hg.2 hw.1 hw.2.1 hw.2.2

end RWZ.ActualFiniteSpectralContour
