import RWZ.QNMExhaustionError

namespace RWZ.QNMExhaustion
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

theorem center_norm_bound (n : ℕ) : ‖PhysicalQNM.center n‖≤realCenter n+height := by
  have hR : 0<realCenter n := by unfold realCenter;positivity
  have hh : 0<height := lt_trans (by norm_num) height_clearance
  unfold PhysicalQNM.center
  apply (norm_sub_le _ _).trans_eq
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]

theorem near_center_large_index (N : ℕ) {s : ℂ}
    (hlarge : radius+realCenter N+height+1≤‖s‖) {n : ℕ}
    (hs : s∈closedBall (PhysicalQNM.center n) radius) : N≤n := by
  have hd : ‖s-PhysicalQNM.center n‖≤radius := by simpa only [mem_closedBall,dist_eq_norm] using hs
  have hb : ‖s‖≤radius+realCenter n+height := by
    have hn : ‖s‖≤‖s-PhysicalQNM.center n‖+‖PhysicalQNM.center n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (s-PhysicalQNM.center n) (PhysicalQNM.center n)
    linarith only [hn,hd,center_norm_bound n]
  by_contra h
  have hnN : (n:ℝ)≤(N:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
  unfold realCenter at hb hlarge
  linarith only [hb,hlarge,hnN]

/-- Every sufficiently high actual right-bank zero belongs to the
previously constructed simple family. No pole-free region or exhaustive
family premise appears in this actual wrapper. -/
theorem actual_RW_high_zero_exhaustion (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, ∃ N0 : ℕ, 1≤R0 ∧ ∀ s : ℂ,
      s.re≤0 → s.im<0 → R0≤‖s‖ →
      (PhysicalIncidence.Ainc .axial ell hell 1 s=0 ↔
        ∃ n : ℕ, N0≤n ∧ s=sPole ell hell n) := by
  obtain ⟨a,ha,hsmall⟩ := actual_RW_zero_model_small ell hell
  obtain ⟨N,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  let R0 := max a (radius+realCenter N+height+1)
  refine ⟨R0,N,ha.trans (le_max_left _ _),?_⟩
  intro s hre him hn
  constructor
  · intro hz
    obtain ⟨n,hmem⟩ := small_model_near_center hre
      (hsmall s hre him ((le_max_left _ _).trans hn) hz)
    have hi : N≤n := near_center_large_index N ((le_max_right _ _).trans hn) hmem
    exact ⟨n,hi,(hroots n hi).incidence_unique s hmem hz⟩
  · rintro ⟨n,hi,rfl⟩
    exact (hroots n hi).incidence_zero

end RWZ.QNMExhaustion
