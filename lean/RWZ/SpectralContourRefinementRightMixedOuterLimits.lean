import RWZ.SpectralContourRefinementRightMixedOuterBounds

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

private theorem rectangle_decay_limit (C κ : ℝ) (hκ : 0<κ) :
    Tendsto (fun R : ℝ=>C*Real.exp (-κ*R)+C/(κ*R)) atTop (𝓝 0) := by
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hκ)).const_mul C
  have hi := (tendsto_id.const_mul_atTop hκ).const_div_atTop C
  simpa only [neg_mul,mul_zero,add_zero] using he.add hi

/-- Actual reflected upper rectangles vanish in their own strict time
interval. No FULL lower-half-plane estimate is used. -/
theorem actual_upper_outer_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T<X+Y)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun R : ℝ=>outerUpperBank (upperReflected p ell hell σ T X Y) σ R)
      atTop (𝓝 0) := by
  obtain ⟨R0,C,κ,_,_,hκ,hb⟩ := actual_upper_outer_bound p ell hell hX hY hT
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (rectangle_decay_limit C κ hκ)
  filter_upwards [eventually_ge_atTop R0] with R hR
  exact hb σ hσ R hR

/-- Actual lower DIRECT rectangles vanish for T>|X-Y|, without
substituting the FULL-NIA condition T>|X|+|Y|. -/
theorem actual_lower_outer_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hT : |X-Y|<T)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun R : ℝ=>outerLowerBank (RightJost.directFrequencyIntegrand p ell σ T X Y) σ R)
      atTop (𝓝 0) := by
  obtain ⟨C,κ,_,hκ,hb⟩ := actual_lower_outer_bound p ell hell hX hY hT
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (rectangle_decay_limit C κ hκ)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  exact hb σ hσ R hR

/-- Both actual components on all four outer rectangles, at the SAME
radius, tend to zero in the strict RIGHT mixed interval. -/
theorem actual_mixed_outer_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hd : |X-Y|<T) (hS : T<X+Y) :
    Tendsto (mixedOuter p ell hell T X Y) atTop (𝓝 0) := by
  have hu := actual_upper_outer_vanishes p ell hell hX hY hS (Or.inl rfl)
  have hv := actual_upper_outer_vanishes p ell hell hX hY hS (Or.inr rfl)
  have hl := actual_lower_outer_vanishes p ell hell hX hY hd (Or.inl rfl)
  have hm := actual_lower_outer_vanishes p ell hell hX hY hd (Or.inr rfl)
  simpa only [mixedOuter,add_zero] using ((hu.add hv).add hl).add hm

end RWZ.SpectralContourRefinement.RightMixed
