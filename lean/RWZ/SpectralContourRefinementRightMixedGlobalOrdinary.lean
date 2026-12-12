import RWZ.SpectralContourRefinementRightMixedGlobalTail

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Consumed closed-ball limit argument. No interchange of nonuniform
singular integrals is assumed: the joint limit and each genuine inner
limit are first proved for the actual expressions. -/
private theorem iterated_of_joint (F : ℕ×ℝ→ℂ) (g : ℝ→ℂ) (L : ℂ)
    (hj : Tendsto F (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 L))
    (hi : ∀ᶠ ε in 𝓝[>] (0:ℝ),Tendsto (fun n : ℕ=>F (n,ε)) atTop (𝓝 (g ε))) :
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨pa,hpa,pb,hpb,hb⟩ := eventually_prod_iff.mp
    ((Metric.tendsto_nhds.mp hj) (δ/2) (half_pos hδ))
  filter_upwards [hpb,hi] with ε hε hlim
  have hle : ‖g ε-L‖≤δ/2 := by
    apply le_of_tendsto ((hlim.sub_const L).norm)
    filter_upwards [hpa] with n hn
    exact (show ‖F (n,ε)-L‖<δ/2 by simpa only [dist_eq_norm] using hb hn hε).le
  simpa only [dist_eq_norm] using hle.trans_lt (half_lt_self hδ)

/-- Actual RIGHT mixed inverse after ordinary ultraviolet integration.
Both cuts and all rectangular inner edges retain ONE epsilon before
zero is approached. This is the original physical retarded timeKernel,
not a split inverse. Only strict |X-Y|<T<X+Y is asserted. -/
theorem actual_right_mixed_ordinary_common_epsilon_inverse
    (p : Parity) (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c)
    {T X Y : ℝ} (hX : 0<X) (hY : 0<Y) (hd : |X-Y|<T) (hS : T<X+Y) :
    (∀ ε : ℝ,0<ε →
      IntegrableOn (fun ν=>RightJost.piaCutDensity p ell ν X Y T) (Ioi ε) ∧
      IntegrableOn (fun ν=>RightJost.niaDirectCutDensity p ell ν X Y T) (Ioi ε)) ∧
    Tendsto (commonInfinite p ell hell T X Y) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  refine ⟨fun ε hε=>⟨(actual_positive_cutoff_limit p ell hell hX hY hd hS hε).1,
    (actual_positive_cutoff_limit p ell hell hX hY hd hS hε).2.1⟩,?_⟩
  apply iterated_of_joint
    (fun q : ℕ×ℝ=>commonFinite p ell hell T X Y q.2 (goodRadius q.1))
    (commonInfinite p ell hell T X Y) _
    (actual_right_mixed_common_epsilon_inverse p ell hell c hc hX hY hd hS)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (actual_positive_cutoff_limit p ell hell hX hY hd hS hε).2.2.comp good_radius_atTop

end RWZ.SpectralContourRefinement.RightMixed
