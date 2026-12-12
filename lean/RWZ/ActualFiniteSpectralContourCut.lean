import RWZ.ActualFiniteSpectralContourEdges

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex MeasureTheory Finset
open scoped Topology BigOperators Interval

noncomputable def cutValue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (T X Y ν : ℝ) : ℂ :=
  Complex.exp ((-ν*T:ℝ):ℂ)*ContinuedUP.green p ell hell σ (-(ν:ℂ)) X Y

noncomputable def cutJump (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y ν : ℝ) : ℂ :=
  Complex.exp ((-ν*T:ℝ):ℂ)*(ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y-
    ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y)

noncomputable def axisWeight (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (j : ℕ) : ℂ :=
  meshWeight P.F P.ε 1 (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) 0 j

noncomputable def remainingCut (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    (p : Parity) (T X Y : ℝ) : ℂ := by
  classical
  exact ∑ j ∈ range 5, if axisWeight ell hell P j=1 ∧ yGrid P.ε P.R c P.δ (j+1)<0 then
    (∫ ν in -(yGrid P.ε P.R c P.δ (j+1))..-(yGrid P.ε P.R c P.δ j), cutJump p ell hell T X Y ν)
    else 0

theorem negative_cut_derivative (ν : ℝ) :
    HasDerivAt (fun t : ℝ => -I*(t:ℂ)) (-I) ν := by
  convert (Complex.ofRealCLM.hasDerivAt (x:=ν)).const_mul (-I) using 1
  simp

/-- An actual retained axis edge cannot cross the excluded origin.
It lies wholly on the physical positive axis or wholly on the NIA. -/
theorem retained_axis_separation (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    {j : ℕ} (hj : j<5) (hw : axisWeight ell hell P j=1) :
    0<yGrid P.ε P.R c P.δ j ∨ yGrid P.ε P.R c P.δ (j+1)<0 := by
  have hg := fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c
  have hc := mesh_weight_clean P.F P.ε (Or.inl rfl) _ _ 0 j hw
  by_cases hp : 0<yGrid P.ε P.R c P.δ j
  · exact Or.inl hp
  right
  by_contra hn
  have hz := point_mem_cell (Or.inl rfl) (hg.1 0 (by norm_num)).2.1 (hg.2 j hj).2.1
    (show (0:ℝ)∈Set.Icc (xGrid P.ε P.R P.δ 0) (xGrid P.ε P.R P.δ 1) by
      simpa [xGrid] using And.intro (le_refl (0:ℝ)) P.ε_pos.le)
    (show (0:ℝ)∈Set.Icc (yGrid P.ε P.R c P.δ j) (yGrid P.ε P.R c P.δ (j+1)) from
      ⟨le_of_not_gt hp,le_of_not_gt hn⟩)
  exact (hc _ hz).2 (by simp [originBox,point,P.ε_pos])

theorem positive_axis_edges_equal (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ)
    {u v : ℝ} (hu : 0<u) (huv : u≤v) :
    vEdge (integrand p ell hell 1 T X Y) 1 0 u v=
      vEdge (integrand p ell hell (-1) T X Y) (-1) 0 u v := by
  unfold vEdge
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le huv] at hy
  simp only [point,mul_zero,Complex.ofReal_zero,zero_add]
  exact actual_integrand_upper_same p ell hell 1 (-1) T X Y (by simpa using hu.trans_le hy.1)

theorem axis_negative_coordinates (f : ℂ→ℂ) (σ u v : ℝ) :
    vEdge f σ 0 u v = ∫ ν in -v..-u, f (-I*(ν:ℂ)) := by
  calc
    _ = ∫ y in u..v, f (-I*((-y:ℝ):ℂ)) := by
      apply intervalIntegral.integral_congr
      intro y _
      exact congrArg f (by simp [point]; ring)
    _ = _ := intervalIntegral.integral_comp_neg
      (f:=fun ν : ℝ => f (-I*(ν:ℂ))) (a:=u) (b:=v)

/-- Literal NIA coordinate substitution, with the orientation reversal
in the REAL limits retained. The dk=-i*dnu tangent is recorded separately. -/
theorem negative_axis_edge (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {u v : ℝ} (huv : u≤v) (hv : v<0) :
    vEdge (integrand p ell hell σ T X Y) σ 0 u v=
      ∫ ν in -v..-u, cutValue p ell hell σ T X Y ν := by
  rw [axis_negative_coordinates]
  apply intervalIntegral.integral_congr
  intro ν hν
  rw [Set.uIcc_of_le (neg_le_neg huv)] at hν
  exact actual_integrand_cut p ell hell hσ T X Y ((neg_pos.mpr hv).trans_le hν.1)

theorem actual_cut_value_integrable (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {j : ℕ} (hj : j<5)
    (hw : axisWeight ell hell P j=1) (hv : yGrid P.ε P.R c P.δ (j+1)<0) :
    IntervalIntegrable (cutValue p ell hell σ T X Y) volume
      (-(yGrid P.ε P.R c P.δ (j+1))) (-(yGrid P.ε P.R c P.δ j)) := by
  have hws : meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) 0 j=1 := by
    rcases hσ with rfl|rfl
    · exact hw
    · rw [←mesh_weight_axis]; exact hw
  have hi := (actual_plan_cell_edges ell hell P p hσ T X Y (by norm_num : 0<3) hj hws).2.2.1
  simp only [xGrid, ite_true, ite_false] at hi
  have hn := (IntervalIntegrable.iff_comp_neg.mp hi).symm
  apply hn.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with ν hν
  have hν' := Set.uIoc_subset_uIcc hν
  have hg := (fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c).2 j hj
  rw [Set.uIcc_of_le (neg_le_neg hg.2.1)] at hν'
  have he : point σ 0 (-ν)= -I*(ν:ℂ) := by simp [point]; ring
  rw [he]
  exact actual_integrand_cut p ell hell hσ T X Y ((neg_pos.mpr hv).trans_le hν'.1)

/-- A retained negative-axis edge equals the integral of the actual
right-minus-left full Green jump, with genuine interval integrability. -/
theorem actual_cut_edge_difference (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    (p : Parity) (T X Y : ℝ) {j : ℕ} (hj : j<5) (hw : axisWeight ell hell P j=1)
    (hv : yGrid P.ε P.R c P.δ (j+1)<0) :
    vEdge (integrand p ell hell 1 T X Y) 1 0 (yGrid P.ε P.R c P.δ j) (yGrid P.ε P.R c P.δ (j+1))-
      vEdge (integrand p ell hell (-1) T X Y) (-1) 0 (yGrid P.ε P.R c P.δ j) (yGrid P.ε P.R c P.δ (j+1))=
      ∫ ν in -(yGrid P.ε P.R c P.δ (j+1))..-(yGrid P.ε P.R c P.δ j), cutJump p ell hell T X Y ν := by
  have hg := (fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c).2 j hj
  rw [negative_axis_edge p ell hell (Or.inl rfl) T X Y hg.2.1 hv,
    negative_axis_edge p ell hell (Or.inr rfl) T X Y hg.2.1 hv,
    ←intervalIntegral.integral_sub
      (actual_cut_value_integrable ell hell P p (Or.inl rfl) T X Y hj hw hv)
      (actual_cut_value_integrable ell hell P p (Or.inr rfl) T X Y hj hw hv)]
  apply intervalIntegral.integral_congr
  intro ν _
  unfold cutValue cutJump
  ring

/-- The remaining NIA edges really stay in the requested finite positive
window. No origin point or deleted singular segment is integrated. -/
theorem actual_retained_cut_bounds (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    {j : ℕ} (hj : j<5) (hw : axisWeight ell hell P j=1)
    (hv : yGrid P.ε P.R c P.δ (j+1)<0) :
    P.ε≤ -(yGrid P.ε P.R c P.δ (j+1)) ∧
      -(yGrid P.ε P.R c P.δ (j+1))≤ -(yGrid P.ε P.R c P.δ j) ∧
      -(yGrid P.ε P.R c P.δ j)≤P.R := by
  have hg := fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c
  have hc := mesh_weight_clean P.F P.ε (Or.inl rfl) _ _ 0 j hw
  refine ⟨?_,neg_le_neg (hg.2 j hj).2.1,by linarith [(hg.2 j hj).1]⟩
  by_contra he
  have hz := point_mem_cell (Or.inl rfl) (hg.1 0 (by norm_num)).2.1 (hg.2 j hj).2.1
    (show (0:ℝ)∈Set.Icc (xGrid P.ε P.R P.δ 0) (xGrid P.ε P.R P.δ 1) by
      simpa [xGrid] using And.intro (le_refl (0:ℝ)) P.ε_pos.le)
    (show yGrid P.ε P.R c P.δ (j+1)∈Set.Icc (yGrid P.ε P.R c P.δ j)
      (yGrid P.ε P.R c P.δ (j+1)) from ⟨(hg.2 j hj).2.1,le_rfl⟩)
  apply (hc _ hz).2
  change |(point 1 0 (yGrid P.ε P.R c P.δ (j+1))).re|<P.ε ∧
    |(point 1 0 (yGrid P.ε P.R c P.δ (j+1))).im|<P.ε
  simp only [point,one_mul,Complex.ofReal_zero,zero_add,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,mul_one,add_zero,abs_zero]
  exact ⟨P.ε_pos,by rw [abs_of_neg hv]; exact lt_of_not_ge he⟩

/-- Exact two-bank slit sum, with the positive-axis traces cancelled by
their actual UHP identity and every deleted negative-axis segment omitted. -/
theorem actual_axis_jump_sum (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    (p : Parity) (T X Y : ℝ) :
    (∑ j ∈ range 5, axisWeight ell hell P j*
      (vEdge (integrand p ell hell 1 T X Y) 1 0 (yGrid P.ε P.R c P.δ j) (yGrid P.ε P.R c P.δ (j+1))-
       vEdge (integrand p ell hell (-1) T X Y) (-1) 0 (yGrid P.ε P.R c P.δ j) (yGrid P.ε P.R c P.δ (j+1))))=
      remainingCut ell hell P p T X Y := by
  classical
  unfold remainingCut
  apply sum_congr rfl
  intro j hj
  rcases mesh_weight_binary P.F P.ε 1 _ _ 0 j with hw|hw
  · change axisWeight ell hell P j=0 at hw
    simp [hw]
  · change axisWeight ell hell P j=1 at hw
    by_cases hv : yGrid P.ε P.R c P.δ (j+1)<0
    · simpa [hw,hv] using actual_cut_edge_difference ell hell P p T X Y (mem_range.mp hj) hw hv
    · have hu := (retained_axis_separation ell hell P (mem_range.mp hj) hw).resolve_right hv
      have he := positive_axis_edges_equal p ell hell T X Y hu
        ((fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c).2 j (mem_range.mp hj)).2.1
      simp [hw,hv,he]

end RWZ.ActualFiniteSpectralContour
