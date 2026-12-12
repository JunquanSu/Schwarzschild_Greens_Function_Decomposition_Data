import RWZ.SpectralContourCompletionLimits
import RWZ.SpectralContourRefinementOriginBoundWindow

namespace RWZ.MixedRealAxis
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- The actual full upper trace inherits the two compatible-bank bounds.
Radius and constant are physical outputs, not caller premises. -/
theorem actual_upper_origin_window (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∃ρ K : ℝ,0<ρ ∧ ρ<1 ∧ 0<K ∧ ∀k : ℂ,k≠0 → ‖k‖≤ρ →
      ‖upperIntegrand p ell hell T X Y k‖≤K := by
  obtain ⟨ρ,K,hρ,hρ1,hK,hb⟩ :=
    SpectralContourRefinement.actual_full_integrand_origin_window p ell hell T X Y
  refine ⟨ρ,K,hρ,hρ1,hK,?_⟩
  intro k hk hn
  by_cases hr : 0≤k.re
  · simpa only [upperIntegrand,if_pos hr,one_mul] using hb 1 (Or.inl rfl) k hk hn (by simpa using hr)
  · have hneg : 0≤(-1:ℝ)*k.re := by linarith
    simpa only [upperIntegrand,if_neg hr] using hb (-1) (Or.inr rfl) k hk hn hneg

/-- The SAME literal left-to-right upper indentation used in the finite
connected Bromwich theorem: theta runs pi DOWN TO zero. -/
noncomputable def upperOriginArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y ε : ℝ) : ℂ :=
  ∫θ in Real.pi..(0:ℝ),deriv (circleMap 0 ε) θ •
    upperIntegrand p ell hell T X Y (circleMap 0 ε θ)

theorem actual_upper_origin_arc_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∃ρ C : ℝ,0<ρ ∧ 0<C ∧ ∀ε : ℝ,0<ε → ε≤ρ →
      ‖upperOriginArc p ell hell T X Y ε‖≤C*ε := by
  obtain ⟨ρ,K,hρ,_,hK,hb⟩ := actual_upper_origin_window p ell hell T X Y
  refine ⟨ρ,Real.pi*K,hρ,mul_pos Real.pi_pos hK,?_⟩
  intro ε hε he
  have hnorm (θ : ℝ) : ‖deriv (circleMap 0 ε) θ‖=ε := by
    simp [deriv_circleMap,norm_mul,norm_circleMap_zero,abs_of_pos hε]
  have hbound (θ : ℝ) : ‖deriv (circleMap 0 ε) θ •
      upperIntegrand p ell hell T X Y (circleMap 0 ε θ)‖≤ε*K := by
    rw [norm_smul,hnorm]
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact hb _ (circleMap_ne_center hε.ne') (by simpa [norm_circleMap_zero,abs_of_pos hε] using he)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=Real.pi) (b:=(0:ℝ)) (C:=ε*K) (fun θ _=>hbound θ)
  change ‖upperOriginArc p ell hell T X Y ε‖≤_ at hi ⊢
  convert hi using 1 <;> simp only [sub_zero,zero_sub,abs_neg,abs_of_pos Real.pi_pos] <;> ring

/-- Actual FULL origin disappearance at every finite T,X,Y. This is not
an assertion that either split-component origin arc disappears. -/
theorem actual_upper_origin_arc_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    Tendsto (upperOriginArc p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨ρ,C,hρ,hC,hb⟩ := actual_upper_origin_arc_bound p ell hell T X Y
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun ε : ℝ=>C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul
      (show Tendsto (fun ε : ℝ=>ε) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  apply squeeze_zero' (Eventually.of_forall (fun ε=>norm_nonneg _)) _ hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds hρ)] with ε hε he
  exact hb ε hε he.le

end RWZ.MixedRealAxis
