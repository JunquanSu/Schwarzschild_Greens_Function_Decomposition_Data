import RWZ.CompactSourceParameterFinite

/-! Actual whole-line classical source action, with common finite cutoffs. -/
namespace RWZ.CompactSourceParameter
open Set Filter MeasureTheory GreenKernel
open scoped Topology
variable {A : ℝ → ℂ}

noncomputable def action (H U : ClassicalSolution A) (f : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  ∫ Y : ℝ, radialKernel H U P.2 Y*f (P.1,Y)

theorem slice_compact {f : ℝ×ℝ → ℂ} (hfc : HasCompactSupport f) (z : ℝ) :
    HasCompactSupport (fun Y : ℝ => f (z,Y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hfc.isCompact.image continuous_snd)
  intro Y hY
  exact ⟨(z,Y),subset_tsupport f hY,rfl⟩

/-- A single finite source cutoff works for every parameter z. -/
theorem common_cutoff {f : ℝ×ℝ → ℂ} (hfc : HasCompactSupport f) (x : ℝ) :
    ∃ a b : ℝ, a<x ∧ x<b ∧ ∀ z : ℝ, Function.support (fun Y => f (z,Y)) ⊆ Ioc a b := by
  have hk := hfc.isCompact.image continuous_snd
  obtain ⟨l,hl⟩ := hk.bddBelow
  obtain ⟨u,hu⟩ := hk.bddAbove
  refine ⟨min l x-1,max u x+1,by linarith [min_le_right l x],
    by linarith [le_max_right u x],?_⟩
  intro z Y hY
  have hm : Y ∈ Prod.snd '' tsupport f := ⟨(z,Y),subset_tsupport f hY,rfl⟩
  exact ⟨by linarith [hl hm,min_le_left l x],by linarith [hu hm,le_max_left u x]⟩

theorem action_integrable (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (P : ℝ×ℝ) :
    Integrable (fun Y : ℝ => radialKernel H U P.2 Y*f (P.1,Y)) :=
  PhysicalCompactInverse.integrable H U
    (hf.comp (continuous_const.prodMk continuous_id)) (slice_compact hfc P.1) P.2

theorem action_eq_finiteSplit (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) {a b : ℝ}
    (hsupp : ∀ z : ℝ, Function.support (fun Y => f (z,Y)) ⊆ Ioc a b)
    (P : ℝ×ℝ) (ha : a≤P.2) (hb : P.2≤b) :
    action H U f P = finiteSplit H U f a b P := by
  change PhysicalCompactInverse.action H U (fun Y => f (P.1,Y)) P.2 = _
  rw [PhysicalCompactInverse.eq_finite H U (hsupp P.1)]
  exact finiteKernelIntegral_eq_action H U (hf.comp (continuous_const.prodMk continuous_id)) ha hb

theorem action_locally_eq_finiteSplit (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) {a b : ℝ}
    (hsupp : ∀ z : ℝ, Function.support (fun Y => f (z,Y)) ⊆ Ioc a b)
    (P : ℝ×ℝ) (ha : a<P.2) (hb : P.2<b) :
    action H U f =ᶠ[𝓝 P] finiteSplit H U f a b := by
  have hn : {Q : ℝ×ℝ | Q.2 ∈ Ioo a b} ∈ 𝓝 P :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨ha,hb⟩
  filter_upwards [hn] with Q hQ
  exact action_eq_finiteSplit H U hf hsupp Q hQ.1.le hQ.2.le

/-- Derived joint continuity for continuous compact sources, also usable for f_z. -/
theorem action_continuous (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Continuous (action H U f) := by
  rw [continuous_iff_continuousAt]
  intro P
  obtain ⟨a,b,ha,hb,hs⟩ := common_cutoff hfc P.2
  exact (finiteSplit_continuous H U hf a b).continuousAt.congr_of_eventuallyEq
    (action_locally_eq_finiteSplit H U hf hs P ha hb)

/-- Joint C1 in (source parameter z, observer x), derived via finite primitives.
Nonzero W is not needed for regularity alone; physical normalization uses the
frozen nonzeroW theorem when the actual classical pair is supplied. -/
theorem action_C1 (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) : ContDiff ℝ 1 (action H U f) := by
  rw [contDiff_iff_contDiffAt]
  intro P
  obtain ⟨a,b,ha,hb,hs⟩ := common_cutoff hfc P.2
  exact (finiteSplit_C1 H U hf a b).contDiffAt.congr_of_eventuallyEq
    (action_locally_eq_finiteSplit H U hf.continuous hs P ha hb)

end RWZ.CompactSourceParameter
#print axioms RWZ.CompactSourceParameter.action_C1
