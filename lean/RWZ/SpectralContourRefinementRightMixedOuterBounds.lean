import RWZ.SpectralContourRefinementRightMixedUniformKernels
import RWZ.SpectralContourRefinementRightMixedUniformDirect
import RWZ.SpectralContourRefinementRightMixedOuterIntegral

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

private theorem point_bank_nonnegative {σ x y : ℝ} (hσ : σ=1 ∨ σ= -1) (hx : 0≤x) :
    0≤σ*(point σ x y).re := by
  rcases hσ with rfl|rfl <;> simpa [point] using hx

/-- A consumed integral instrument; physical wrappers below discharge the
pointwise bound and true ordinary side-integrability automatically. -/
private theorem outer_edges_bound (f : ℂ→ℂ) (σ η R R0 C κ : ℝ)
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hR : 0<R) (hRR : R0≤R) (hC : 0≤C) (hκ : 0<κ)
    (hi : IntervalIntegrable (fun y=>f (point σ R y)) volume 0 (η*R))
    (hb : ∀ k : ℂ,R0≤‖k‖ → 0≤η*k.im → 0≤σ*k.re →
      ‖f k‖≤C/‖k‖*Real.exp (-κ*(η*k.im))) :
    ‖hEdge f σ 0 R (η*R)‖≤C*Real.exp (-κ*R) ∧
      ‖vEdge f σ R 0 (η*R)‖≤C/(κ*R) := by
  have hH (x : ℝ) (hx : x∈Icc 0 R) : ‖f (point σ x (η*R))‖≤C/R*Real.exp (-κ*R) := by
    have he : η*(point σ x (η*R)).im=R := by
      rw [(point_components σ x (η*R)).2]
      rcases hη with rfl|rfl <;> ring
    have ha : |(point σ x (η*R)).im|=R := by
      rw [(point_components σ x (η*R)).2]
      rcases hη with rfl|rfl <;> simp [abs_of_pos hR]
    have hn : R≤‖point σ x (η*R)‖ := ha.symm.trans_le (Complex.abs_im_le_norm _)
    have hp := hb _ (hRR.trans hn) (by rw [he];exact hR.le) (point_bank_nonnegative hσ hx.1)
    rw [he] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (hR.trans_le hn) hR).mpr (mul_le_mul_of_nonneg_left hn hC)) (Real.exp_pos _).le)
  have hV (t : ℝ) (ht : t∈Icc 0 R) : ‖f (point σ R (η*t))‖≤C/R*Real.exp (-κ*t) := by
    have he : η*(point σ R (η*t)).im=t := by
      rw [(point_components σ R (η*t)).2]
      rcases hη with rfl|rfl <;> ring
    have ha : |(point σ R (η*t)).re|=R := by
      rw [(point_components σ R (η*t)).1]
      rcases hσ with rfl|rfl <;> simp [abs_of_pos hR]
    have hn : R≤‖point σ R (η*t)‖ := ha.symm.trans_le (Complex.abs_re_le_norm _)
    have hp := hb _ (hRR.trans hn) (by rw [he];exact ht.1) (point_bank_nonnegative hσ hR.le)
    rw [he] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (hR.trans_le hn) hR).mpr (mul_le_mul_of_nonneg_left hn hC)) (Real.exp_pos _).le)
  exact ⟨horizontal_norm_bound f σ η R C κ hR hH,
    vertical_oriented_norm_bound f σ η R C κ hη hR hC hκ hi hV⟩

/-- ACTUAL upper G+ rectangle estimate in the strict component interval,
using actual connection estimates at every frequency on those sides. -/
theorem actual_upper_outer_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T<X+Y) :
    ∃ R0 C κ : ℝ,1≤R0 ∧ 0<C ∧ 0<κ ∧ ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      ∀ R : ℝ,R0≤R → ‖outerUpperBank (upperReflected p ell hell σ T X Y) σ R‖≤
        C*Real.exp (-κ*R)+C/(κ*R) := by
  obtain ⟨R0,C,κ,hR0,hC,hκ,hb⟩ := actual_reflected_upper_point_bound p ell hell hX hY hT
  refine ⟨R0,C,κ,hR0,hC,hκ,?_⟩
  intro σ hσ R hRR
  have hR : 0<R := zero_lt_one.trans_le (hR0.trans hRR)
  have hI := (actual_upper_half_annulus p ell hell hσ hX hY T (half_pos hR) (half_lt_self hR)).1
  have hv : IntervalIntegrable (fun y=>upperReflected p ell hell σ T X Y (point σ R y)) volume 0 (1*R) := by
    simpa only [one_mul] using hI.2.2.2.2.1
  have hh := outer_edges_bound (upperReflected p ell hell σ T X Y) σ 1 R R0 C κ hσ (Or.inl rfl) hR hRR hC.le hκ hv
    (fun k hn hi hd=>by simpa only [one_mul] using hb σ hσ k hn (by simpa only [one_mul] using hi) hd)
  simp only [one_mul] at hh
  have hsig : ‖(σ:ℂ)*I‖=1 := by rcases hσ with rfl|rfl <;> norm_num
  unfold outerUpperBank
  calc
    _ ≤ ‖hEdge (upperReflected p ell hell σ T X Y) σ 0 R R‖+
        ‖((σ:ℂ)*I)*vEdge (upperReflected p ell hell σ T X Y) σ R 0 R‖ := by
      simpa only [norm_neg] using norm_add_le
        (-hEdge (upperReflected p ell hell σ T X Y) σ 0 R R)
        (((σ:ℂ)*I)*vEdge (upperReflected p ell hell σ T X Y) σ R 0 R)
    _ = _ := by rw [norm_mul,hsig,one_mul]
    _ ≤ _ := add_le_add hh.1 hh.2

/-- ACTUAL lower DIRECT rectangle estimate in T>|X-Y|. It does not
borrow a FULL lower-contour estimate or a FULL-NIA time criterion. -/
theorem actual_lower_outer_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hT : |X-Y|<T) :
    ∃ C κ : ℝ,0<C ∧ 0<κ ∧ ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      ∀ R : ℝ,1≤R → ‖outerLowerBank (RightJost.directFrequencyIntegrand p ell σ T X Y) σ R‖≤
        C*Real.exp (-κ*R)+C/(κ*R) := by
  obtain ⟨C,hC,hb⟩ := actual_direct_point_bound p ell hell hX hY
  let κ:=T-|X-Y|
  have hκ : 0<κ := sub_pos.mpr hT
  refine ⟨C,κ,hC,hκ,?_⟩
  intro σ hσ R hRR
  have hR : 0<R := zero_lt_one.trans_le hRR
  have hI := (actual_lower_half_annulus p ell hell hσ hX hY T (half_pos hR) (half_lt_self hR)).1
  have hv : IntervalIntegrable (fun y=>RightJost.directFrequencyIntegrand p ell σ T X Y (point σ R y)) volume 0 ((-1)*R) := by
    simpa only [neg_one_mul] using hI.2.2.2.2.1.symm
  have hh := outer_edges_bound (RightJost.directFrequencyIntegrand p ell σ T X Y) σ (-1) R 1 C κ hσ (Or.inr rfl) hR hRR hC.le hκ hv
    (fun k hn _ hd=>by
      have h := hb T σ hσ k hn hd
      convert h using 1
      dsimp [κ]
      congr 1
      ring)
  simp only [neg_one_mul] at hh
  have hsig : ‖(σ:ℂ)*I‖=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hrev : vEdge (RightJost.directFrequencyIntegrand p ell σ T X Y) σ R (-R) 0=
      -vEdge (RightJost.directFrequencyIntegrand p ell σ T X Y) σ R 0 (-R) :=
    intervalIntegral.integral_symm (f:=fun y=>RightJost.directFrequencyIntegrand p ell σ T X Y (point σ R y)) 0 (-R)
  unfold outerLowerBank
  rw [hrev,mul_neg,sub_neg_eq_add]
  calc
    _ ≤ ‖hEdge (RightJost.directFrequencyIntegrand p ell σ T X Y) σ 0 R (-R)‖+
        ‖((σ:ℂ)*I)*vEdge (RightJost.directFrequencyIntegrand p ell σ T X Y) σ R 0 (-R)‖ := by
      simpa only [norm_neg] using norm_add_le
        (-hEdge (RightJost.directFrequencyIntegrand p ell σ T X Y) σ 0 R (-R))
        (((σ:ℂ)*I)*vEdge (RightJost.directFrequencyIntegrand p ell σ T X Y) σ R 0 (-R))
    _ = _ := by rw [norm_mul,hsig,one_mul]
    _ ≤ _ := add_le_add hh.1 hh.2

end RWZ.SpectralContourRefinement.RightMixed
