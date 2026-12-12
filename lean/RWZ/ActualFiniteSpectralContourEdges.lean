import RWZ.ActualFiniteSpectralContourPlan

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex MeasureTheory Finset
open scoped Topology BigOperators

theorem actual_plan_cell_edges (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {i j : ℕ} (hi : i<3) (hj : j<5)
    (hw : meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) i j=1) :
    let f := integrand p ell hell σ T X Y
    let x := xGrid P.ε P.R P.δ
    let y := yGrid P.ε P.R c P.δ
    IntervalIntegrable (fun r => f (point σ r (y j))) volume (x i) (x (i+1)) ∧
    IntervalIntegrable (fun r => f (point σ r (y (j+1)))) volume (x i) (x (i+1)) ∧
    IntervalIntegrable (fun t => f (point σ (x i) t)) volume (y j) (y (j+1)) ∧
    IntervalIntegrable (fun t => f (point σ (x (i+1)) t)) volume (y j) (y (j+1)) := by
  have hg := fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c
  exact analytic_physical_edges hσ _ (hg.1 i hi).2.1 (hg.2 j hj).2.1
    (actual_clean_cell_analytic ell hell P.exact_set p hσ T X Y _ _ i j (hg.1 i hi) (hg.2 j hj)
      (mesh_weight_clean P.F P.ε hσ _ _ i j hw))

/-- Every NONZERO horizontal exclusion coefficient has an actual safe
adjacent cell. Thus its literal edge is integrable even though nothing is
assumed about the kernel inside the deleted hole. -/
theorem actual_retained_horizontal_integrable (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ)
    {i j : ℕ} (hi : i<3) (hj : j<4)
    (hn : meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) i j-
      meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) i (j+1)≠0) :
    IntervalIntegrable
      (fun r => integrand p ell hell σ T X Y (point σ r (yGrid P.ε P.R c P.δ (j+1)))) volume
      (xGrid P.ε P.R P.δ i) (xGrid P.ε P.R P.δ (i+1)) := by
  rcases mesh_weight_binary P.F P.ε σ _ _ i j with ha|ha
  · rcases mesh_weight_binary P.F P.ε σ _ _ i (j+1) with hb|hb
    · exact False.elim (hn (by rw [ha,hb,sub_self]))
    · exact (actual_plan_cell_edges ell hell P p hσ T X Y hi (by omega) hb).1
  · exact (actual_plan_cell_edges ell hell P p hσ T X Y hi (by omega) ha).2.1

theorem actual_retained_vertical_integrable (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ)
    {i j : ℕ} (hi : i<2) (hj : j<5)
    (hn : meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) (i+1) j-
      meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) i j≠0) :
    IntervalIntegrable
      (fun t => integrand p ell hell σ T X Y (point σ (xGrid P.ε P.R P.δ (i+1)) t)) volume
      (yGrid P.ε P.R c P.δ j) (yGrid P.ε P.R c P.δ (j+1)) := by
  rcases mesh_weight_binary P.F P.ε σ _ _ (i+1) j with ha|ha
  · rcases mesh_weight_binary P.F P.ε σ _ _ i j with hb|hb
    · exact False.elim (hn (by rw [ha,hb,sub_self]))
    · exact (actual_plan_cell_edges ell hell P p hσ T X Y (by omega) hj hb).2.2.2
  · exact (actual_plan_cell_edges ell hell P p hσ T X Y (by omega) hj ha).2.2.1

/-- The three outer boundary sums are actual connected physical paths,
not merely formal cell labels; all adjacent joins use genuine integrability. -/
theorem actual_plan_joined_bank_identity (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let f := integrand p ell hell σ T X Y
    let x := xGrid P.ε P.R P.δ
    let y := yGrid P.ε P.R c P.δ
    hEdge f σ 0 P.R c-hEdge f σ 0 P.R (-P.R)-((σ:ℂ)*I)*vEdge f σ P.R (-P.R) c+
      ((σ:ℂ)*I)*(∑ j ∈ range 5, meshWeight P.F P.ε σ x y 0 j*meshV f σ x y 0 j)+
      exclusionBoundary (meshH f σ x y) (meshV f σ x y) (meshWeight P.F P.ε σ x y) ((σ:ℂ)*I) 2 4=0 := by
  let f := integrand p ell hell σ T X Y
  let x := xGrid P.ε P.R P.δ
  let y := yGrid P.ε P.R c P.δ
  have hw := fixed_grid_boundary_weights P.F P.ε_pos P.δ_pos P.δ_R P.δ_c P.margin hσ
  have htop : (∑ i ∈ range 3, meshH f σ x y i 5)=hEdge f σ 0 P.R c := by
    have hi (i : ℕ) (hi : i<3) :=
      (actual_plan_cell_edges ell hell P p hσ T X Y hi (by norm_num : 4<5) (hw.1 i hi)).2.1
    simpa [meshH,hEdge,x,y,xGrid,yGrid,f] using
      (intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=3)
        (show ∀ i<3, IntervalIntegrable (fun r => f (point σ r c)) volume (x i) (x (i+1)) from
          fun i hi' => by simpa [yGrid,f,x,y] using hi i hi'))
  have hbottom : (∑ i ∈ range 3, meshH f σ x y i 0)=hEdge f σ 0 P.R (-P.R) := by
    have hi (i : ℕ) (hi : i<3) :=
      (actual_plan_cell_edges ell hell P p hσ T X Y hi (by norm_num : 0<5) (hw.2.1 i hi)).1
    simpa [meshH,hEdge,x,y,xGrid,yGrid,f] using
      (intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=3)
        (show ∀ i<3, IntervalIntegrable (fun r => f (point σ r (-P.R))) volume (x i) (x (i+1)) from
          fun i hi' => by simpa [yGrid,f,x,y] using hi i hi'))
  have houter : (∑ j ∈ range 5, meshV f σ x y 3 j)=vEdge f σ P.R (-P.R) c := by
    have hi (j : ℕ) (hj : j<5) :=
      (actual_plan_cell_edges ell hell P p hσ T X Y (by norm_num : 2<3) hj (hw.2.2 j hj)).2.2.2
    simpa [meshV,vEdge,x,y,xGrid,yGrid,f] using
      (intervalIntegral.sum_integral_adjacent_intervals (a:=y) (n:=5)
        (show ∀ j<5, IntervalIntegrable (fun t => f (point σ P.R t)) volume (y j) (y (j+1)) from
          fun j hj => by simpa [xGrid,f,x,y] using hi j hj))
  have h := actual_plan_bank_identity ell hell P p hσ T X Y
  change (∑ i ∈ range 3, meshH f σ x y i 5)-(∑ i ∈ range 3, meshH f σ x y i 0)-
    ((σ:ℂ)*I)*(∑ j ∈ range 5, meshV f σ x y 3 j)+_+_=0 at h
  rw [htop,hbottom,houter] at h
  exact h

end RWZ.ActualFiniteSpectralContour
