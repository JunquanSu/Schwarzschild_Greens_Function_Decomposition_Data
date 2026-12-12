import RWZ.FrequencyContourMeromorphicKernel

namespace RWZ.FrequencyContourMeromorphic
open Set Filter Metric Complex ExteriorJost
open scoped Topology

noncomputable def latticeFactor (s : ℂ) : ℂ := Complex.sin ((2*Real.pi:ℂ)*s)

theorem lattice_factor_cut (ν : ℝ) :
    latticeFactor (-(ν:ℂ)) = (Real.sin (2*Real.pi*(-ν)):ℂ) := by
  unfold latticeFactor
  rw [Complex.ofReal_sin]
  congr 1
  push_cast
  ring

theorem lattice_factor_isolated (s0 : ℂ) :
    ∀ᶠ s in 𝓝[≠] s0, latticeFactor s ≠ 0 := by
  have ha : AnalyticOnNhd ℂ latticeFactor univ := by
    intro s _
    exact (Complex.differentiable_sin.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  apply (ha s0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro hz
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ s0) hz
  have ht := h (mem_univ (1/4:ℂ))
  have he : latticeFactor (1/4) = 1 := by
    unfold latticeFactor
    rw [show (2*Real.pi:ℂ)*(1/4) = (Real.pi:ℂ)/2 by ring,Complex.sin_pi_div_two]
  rw [he] at ht
  exact one_ne_zero ht

/-- Conservative actual finite-frequency exclusions, COMMON to all X,Y.
All horizon lattice points are retained, including removable ones and the
known polar AS pole. Other entries are actual ordinary full-W zeros.
Membership does not assert that a particular Green numerator has a pole. -/
noncomputable def possibleCutPoles (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) : Set ℝ :=
  {ν | 0 < ν ∧ (latticeFactor (-(ν:ℂ)) = 0 ∨ ContinuedUP.fullW p ell hell σ (-(ν:ℂ)) = 0)}

theorem actual_possible_poles_isolated (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball ν r, t ∈ possibleCutPoles p ell hell σ → t=ν := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    ((lattice_factor_isolated (-(ν:ℂ))).and (actual_germW_isolated p ell hell hσ hν))
  refine ⟨r,hr,?_⟩
  intro t ht hp
  by_contra hne
  have hct : -(t:ℂ) ≠ -(ν:ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.neg_re,Complex.ofReal_re] at h'
    exact hne (neg_injective h')
  have hball : -(t:ℂ) ∈ ball (-(ν:ℂ)) r := by
    simpa only [mem_ball,dist_neg_neg,Complex.isometry_ofReal.dist_eq] using ht
  have hnon := hb ⟨hball,hct⟩
  rcases hp.2 with hlat|hw
  · exact hnon.1 hlat
  · exact hnon.2 ((actual_germW_at_cut p ell hell hσ hp.1).trans hw)

/-- Compact positive frequency windows contain only finitely many common
possible poles. There is no all-low-N nonzero-W premise. -/
theorem actual_compact_possible_poles_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {K : Set ℝ} (hK : IsCompact K) (hKν : K ⊆ Ioi 0) :
    (K ∩ possibleCutPoles p ell hell σ).Finite := by
  classical
  have hl : ∀ z : K, ∃ r : ℝ, 0<r ∧
      ∀ t ∈ ball (z:ℝ) r, t ∈ possibleCutPoles p ell hell σ → t=z :=
    fun z => actual_possible_poles_isolated p ell hell hσ (hKν z.property)
  choose r hr hu using hl
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun z : K => ball (z:ℝ) (r z))
    (fun _ => isOpen_ball) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  refine (t.finite_toSet.image (fun z : K => (z:ℝ))).subset ?_
  intro s hs
  obtain ⟨z,hzt,hzs⟩ := mem_iUnion₂.mp (ht hs.1)
  exact ⟨z,hzt,(hu z s hzs hs.2).symm⟩

theorem actual_annulus_possible_poles_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ε R : ℝ} (hε : 0 < ε) :
    (Icc ε R ∩ possibleCutPoles p ell hell σ).Finite :=
  actual_compact_possible_poles_finite p ell hell hσ isCompact_Icc
    (fun _ h => lt_of_lt_of_le hε h.1)

theorem actual_horizon_rows_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hclear : latticeFactor (-(ν:ℂ)) ≠ 0) (X : ℝ) :
    AnalyticAt ℂ (fun s => (ContinuedUP.incoming p ell hell s).value X) (-(ν:ℂ)) ∧
    AnalyticAt ℂ (fun s => deriv (ContinuedUP.incoming p ell hell s).value X) (-(ν:ℂ)) := by
  have hs : Real.sin (2*Real.pi*(-ν)) ≠ 0 := by
    intro he
    apply hclear
    rw [lattice_factor_cut,he,Complex.ofReal_zero]
  let d := horizonUpperModesExpansion p ell hell
  have ha := horizon_disk_bounds_canonical_state_analytic d X (-(ν:ℂ)) (by simpa using hs)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp ha
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ha
  refine ⟨h0,?_⟩
  convert h1 using 1
  funext s
  exact (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv

/-- Off the retained finite exclusions there is a genuine analytic full
bank Green germ, for every source and observer, with natural nonzero W. -/
theorem actual_green_analytic_off_exclusions (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν)
    (hreg : ν ∉ possibleCutPoles p ell hell σ) (X Y : ℝ) :
    AnalyticAt ℂ (fun s => germGreen p ell hell σ s X Y) (-(ν:ℂ)) := by
  have hclear : latticeFactor (-(ν:ℂ)) ≠ 0 := fun h => hreg ⟨hν,Or.inl h⟩
  have hw : germW p ell hell σ (-(ν:ℂ)) ≠ 0 := by
    rw [actual_germW_at_cut p ell hell hσ hν]
    exact fun h => hreg ⟨hν,Or.inr h⟩
  have hh := actual_horizon_rows_analytic p ell hell hclear 0
  have hu := actual_UP_germ_analytic p ell hell hσ hν 0
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hu
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hu
  have hwA : AnalyticAt ℂ (germW p ell hell σ) (-(ν:ℂ)) :=
    (hh.1.mul h1).sub (h0.mul hh.2)
  exact ((actual_horizon_rows_analytic p ell hell hclear (min X Y)).1.mul
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
      (actual_UP_germ_analytic p ell hell hσ hν (max X Y)))).div hwA hw

end RWZ.FrequencyContourMeromorphic
