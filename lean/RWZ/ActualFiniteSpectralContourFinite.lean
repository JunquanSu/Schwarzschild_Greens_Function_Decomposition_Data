import RWZ.ActualFiniteSpectralContourRegularity

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex ExteriorJost FrequencyContourMeromorphic
open scoped Topology

theorem frequency_punctured (k : ℂ) :
    Tendsto (fun z : ℂ => -I*z) (𝓝[≠] k) (𝓝[≠] (-I*k)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (by fun_prop : ContinuousAt (fun z : ℂ => -I*z) k).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change -I*z ≠ -I*k
    exact fun h => hz (mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) h)

theorem physical_damping_re (σ : ℝ) (k : ℂ) :
    (damping (-I*k) σ).re=σ*k.re := by
  simp [damping,speed,Complex.mul_re,Complex.mul_im]
  ring

theorem lower_tilt {σ : ℝ} {k : ℂ} (hi : k.im<0) (hb : 0≤σ*k.re) :
    -I*k∈ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
  change 0<(ExteriorCollar.damping (-I*k) bankDerivativeTilt σ).re
  have he : (ExteriorCollar.damping (-I*k) bankDerivativeTilt σ).re =
      -k.im/8+σ*k.re := by
    simp [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  linarith

theorem lower_germW_ordinary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hi : k.im<0) (hb : 0≤σ*k.re) :
    germW p ell hell σ (-I*k)=ContinuedUP.fullW p ell hell σ (-I*k) := by
  have hz : -I*k≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have hd : 0≤(damping (-I*k) σ).re := by rw [physical_damping_re]; exact hb
  rw [ContinuedUP.fullW_at p ell hell σ (-I*k) 0]
  unfold germW
  rw [bank_derivative_UP_overlap p ell hell hσ (lower_tilt hi hb) hz hd 0]
  rfl

theorem lower_possible_cleared (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hi : k.im<0) (hb : 0≤σ*k.re)
    (hp : PossiblePoint p ell hell σ k) :
    latticeFactor (-I*k)=0 ∨ germW p ell hell σ (-I*k)=0 := by
  rcases hp with hz|⟨_,hr⟩
  · simp [hz] at hi
  rcases hr with ⟨_,hw⟩|⟨hr,hc⟩
  · exact Or.inr ((lower_germW_ordinary p ell hell hσ hi hb).trans hw)
  · have hs : -I*k= -((-k.im:ℝ):ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
    rcases hc.2 with hl|hw
    · exact Or.inl (by rwa [hs])
    · right
      rw [lower_germW_ordinary p ell hell hσ hi hb,hs]
      exact hw

/-- Genuine closed-bank local finiteness, INCLUDING every finite cut
center. The nonzero actual denominator germ is a proved frozen input. -/
theorem actual_possible_point_isolated (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hb : 0≤σ*k.re) (hk0 : k≠0) :
    ∃ r : ℝ, 0<r ∧ ∀ z∈ball k r, 0≤σ*z.re → PossiblePoint p ell hell σ z → z=k := by
  have hlocal : ∀ᶠ z in 𝓝[≠] k, 0≤σ*z.re → ¬PossiblePoint p ell hell σ z := by
    by_cases hu : 0<k.im
    · filter_upwards [nhdsWithin_le_nhds
        (Complex.continuous_im.continuousAt.eventually (eventually_gt_nhds hu))] with z hz _ hp
      rcases hp with he|⟨hi,_⟩
      · simp [he] at hz
      · linarith
    by_cases hs : 0<σ*k.re
    · have hd := (physical_bank_dictionary σ k).mpr hs
      have hw := ((PhysicalIncidence.fullW_strict_analytic p ell hell hσ (-I*k) hd).eventually_eq_zero_or_eventually_ne_zero).resolve_left
          (actual_strict_W_not_locally_zero p ell hell hσ hd)
      have hnear : ∀ᶠ z in 𝓝 k, 0<σ*z.re :=
        (by fun_prop : Continuous (fun z : ℂ => σ*z.re)).continuousAt.eventually (eventually_gt_nhds hs)
      filter_upwards [(frequency_punctured k).eventually hw,nhdsWithin_le_nhds hnear] with z hz hs _ hp
      rcases hp with he|⟨_,hr⟩
      · simp [he] at hs
      rcases hr with ⟨_,hw⟩|⟨hr,_⟩
      · exact hz hw
      · simp [hr] at hs
    · have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
      have hkr : k.re=0 := (mul_eq_zero.mp (le_antisymm (le_of_not_gt hs) hb)).resolve_left hσ0
      have hki : k.im<0 := lt_of_le_of_ne (le_of_not_gt hu) (by
        intro he
        exact hk0 (Complex.ext hkr he))
      have hν : 0< -k.im := neg_pos.mpr hki
      have he : -I*k= -((-k.im:ℝ):ℂ) := by
        apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hkr]
      have hw := actual_germW_isolated p ell hell hσ hν
      rw [←he] at hw
      have ht := (frequency_punctured k).eventually
        ((lattice_factor_isolated (-I*k)).and hw)
      filter_upwards [ht,nhdsWithin_le_nhds
        (Complex.continuous_im.continuousAt.eventually (eventually_lt_nhds hki))] with z hz hzi hzb hp
      exact (lower_possible_cleared p ell hell hσ hzi hzb hp).elim hz.1 hz.2
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhdsWithin_iff.mp hlocal
  refine ⟨r,hr,?_⟩
  intro z hz hzb hp
  by_contra hne
  exact (hb' ⟨hz,hne⟩ hzb) hp

/-- Automatic finite actual exclusions on ANY compact nonzero part of a
closed bank. The SAME source W makes this set independent of ALL X,Y. -/
theorem actual_compact_possible_finite (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {K : Set ℂ} (hK : IsCompact K)
    (hKB : ∀ k∈K, 0≤σ*k.re ∧ k≠0) : {k∈K | PossiblePoint p ell hell σ k}.Finite := by
  classical
  have hl : ∀ z : K, ∃ r : ℝ, 0<r ∧ ∀ k∈ball (z:ℂ) r,
      0≤σ*k.re → PossiblePoint p ell hell σ k → k=z :=
    fun z => actual_possible_point_isolated p ell hell hσ (hKB z z.property).1 (hKB z z.property).2
  choose r hr hu using hl
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun z : K => ball (z:ℂ) (r z))
    (fun _ => isOpen_ball) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  refine (t.finite_toSet.image (fun z : K => (z:ℂ))).subset ?_
  intro k hk
  obtain ⟨z,hzt,hzk⟩ := mem_iUnion₂.mp (ht hk.1)
  exact ⟨z,hzt,(hu z k hzk (hKB k hk.1).1 hk.2).symm⟩

/-- Automatic finite exclusion set on EVERY positive finite annulus.
No caller nonzero-W/analyticity/classification premise. -/
theorem actual_annulus_exclusions (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ε R : ℝ} (hε : 0<ε) :
    ∃ F : Finset ℂ, ∀ k : ℂ, ε≤‖k‖ → ‖k‖≤R → 0≤σ*k.re →
      (PossiblePoint p ell hell σ k ↔ k∈F) := by
  classical
  let K : Set ℂ := (closedBall 0 R ∩ {k | ε≤‖k‖}) ∩ {k | 0≤σ*k.re}
  have hK : IsCompact K :=
    ((isCompact_closedBall (0:ℂ) R).inter_right (isClosed_le continuous_const continuous_norm)).inter_right
      (isClosed_le continuous_const (by fun_prop : Continuous (fun k : ℂ => σ*k.re)))
  have hKB : ∀ k∈K, 0≤σ*k.re ∧ k≠0 := by
    intro k hk
    refine ⟨hk.2,?_⟩
    intro he
    have h := hk.1.2
    simp [he] at h
    linarith
  have hf := actual_compact_possible_finite p ell hell hσ hK hKB
  refine ⟨hf.toFinset,?_⟩
  intro k hlo hhi hb
  have hk : k∈K := ⟨⟨by simpa using hhi,hlo⟩,hb⟩
  simp only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,hk,true_and]

end RWZ.ActualFiniteSpectralContour
