import RWZ.PolarQNMPairedParity

namespace RWZ.PolarQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- A genuine ACTUAL paired lower bound, when the leading paired phase
does not vanish. The exceptional times are NOT covered by this lemma. -/
theorem actual_scaled_pair_lower (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X≠0) (hY : Y≠0) (T : ℝ) (hphase : Real.sin (height*(T-(|X|+|Y|)))≠0) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →c≤‖scaledPair ell hell n X Y T‖ := by
  obtain ⟨Np,CP,hCP,hP⟩ := actual_scaled_pair_parity_error ell hell hX hY T
  obtain ⟨Nr,c,hc,hR⟩ := PhysicalQNMPaired.actual_all_scaled_pair_lower ell hell hX hY T hphase
  obtain ⟨Nc,hcut⟩ := index_cutoff ell (2*CP/c) 0
  refine ⟨max Np (max Nr Nc),c/2,half_pos hc,?_⟩
  intro n hn
  have hnp := (le_max_left _ _).trans hn
  have hnr := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hRb := (hcut n hnc).1
  have hp : CP/realCenter n≤c/2 := by
    apply (div_le_iff₀ (realCenter_pos n)).mpr
    have hh := mul_le_mul_of_nonneg_left hRb hc.le
    have hid : c*(2*CP/c)=2*CP := by field_simp
    rw [hid] at hh
    nlinarith
  have ht := norm_sub_norm_le
    (-parityWeight X Y*PhysicalQNMPaired.allScaledPair ell hell n X Y T) (scaledPair ell hell n X Y T)
  rw [norm_mul,norm_neg,parityWeight_norm,one_mul] at ht
  have hid : -parityWeight X Y*PhysicalQNMPaired.allScaledPair ell hell n X Y T-scaledPair ell hell n X Y T=
      -(scaledPair ell hell n X Y T+parityWeight X Y*PhysicalQNMPaired.allScaledPair ell hell n X Y T) := by ring
  rw [hid,norm_neg] at ht
  linarith [hR n hnr,(hP n hnp).trans hp]

theorem actual_early_pair_lower (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) :
    ∃ N0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, N0 ≤ n → c ≤ ‖pairedMode ell hell n X Y T‖ := by
  obtain ⟨N0,c,hc,hb⟩ := actual_scaled_pair_lower ell hell hX hY T hphase
  let g := |X|+|Y|-T
  have hg : 0 < g := by dsimp [g]; linarith
  refine ⟨N0,c*g,mul_pos hc hg,?_⟩
  intro n hn
  have hR := realCenter_pos n
  have hcoef : realCenter n*Real.exp (realCenter n*(T-(|X|+|Y|))) ≤ 1/g := by
    rw [show realCenter n*(T-(|X|+|Y|))=-(realCenter n*g) by dsimp [g]; ring,Real.exp_neg,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) hg).mpr
    nlinarith [Real.add_one_le_exp (realCenter n*g)]
  have hh := hb n hn
  rw [scaledPair,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    Complex.norm_exp] at hh
  have hre : ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ)).re=realCenter n*(T-(|X|+|Y|)) := by simp
  rw [hre] at hh
  have hd : c ≤ ‖pairedMode ell hell n X Y T‖/g := by
    exact hh.trans ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (by ring))
  exact (le_div_iff₀ hg).mp hd

theorem actual_early_pair_term_test (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) (N : ℕ) :
    ¬ Tendsto (pairedTail ell hell N X Y T) atTop (𝓝 0) := by
  obtain ⟨N0,c,hc,hb⟩ := actual_early_pair_lower ell hell hX hY hT hphase
  intro ht
  have hsmall := ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hc))
  have hlarge : ∀ᶠ j : ℕ in atTop, c ≤ ‖pairedTail ell hell N X Y T j‖ := by
    filter_upwards [eventually_ge_atTop N0] with j hj
    exact hb (N+j) (by omega)
  obtain ⟨j,hj,hj'⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hj') hj

/-- Ordinary natural-order partial sums, not merely unconditional
Summable, fail in the strict outside noncancelling phase domain. -/
theorem actual_paired_strict_early (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) (N : ℕ) :
    ¬ ∃ L : ℂ, Tendsto (pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  exact actual_early_pair_term_test ell hell hX hY hT hphase N
    (horizon_modes_ordered_term_test hL)

end RWZ.PolarQNMPaired
