import RWZ.PhysicalQNMPairedAllAsymptotic

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- A genuine ACTUAL paired lower bound, when the leading paired phase
does not vanish. The exceptional times are NOT covered by this lemma. -/
theorem actual_all_scaled_pair_lower (ell : ℕ) (hell : 2 ≤ ell) {X Y : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (T : ℝ) (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) :
    ∃ N0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, N0 ≤ n → c ≤ ‖allScaledPair ell hell n X Y T‖ := by
  obtain ⟨Ne,C,hC,hE⟩ := actual_all_scaled_pair_error ell hell hX hY T
  let A := 2*phaseScale*|Real.sin (height*(T-(|X|+|Y|)))|
  have hA : 0 < A := by dsimp [A]; exact mul_pos (mul_pos (by norm_num) phaseScale_pos) (abs_pos.mpr hphase)
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 (C/A)
  refine ⟨max Ne Nc,A/2,half_pos hA,?_⟩
  intro n hn
  have he := hE n ((le_max_left _ _).trans hn)
  have hc := (hcut n ((le_max_right _ _).trans hn)).2.2.2
  have hsmall : C/Real.sqrt (realCenter n) ≤ A/2 := by
    have hh := mul_le_mul_of_nonneg_left hc hA.le
    have hid : A*((C/A)/Real.sqrt (realCenter n)) = C/Real.sqrt (realCenter n) := by
      simp only [div_eq_mul_inv]
      linear_combination (C*(Real.sqrt (realCenter n))⁻¹)*(mul_inv_cancel₀ hA.ne')
    rw [hid] at hh
    linarith
  have hh := norm_sub_norm_le (allLeadingPair n X Y T) (allScaledPair ell hell n X Y T)
  rw [norm_sub_rev] at hh
  have hl := all_leading_pair_lower n X Y T
  change A ≤ _ at hl
  linarith [he.trans hsmall]

theorem actual_all_outside_pair_lower (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) :
    ∃ N0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, N0 ≤ n → c ≤ ‖pairedMode ell hell n X Y T‖ := by
  obtain ⟨N0,c,hc,hb⟩ := actual_all_scaled_pair_lower ell hell hX hY T hphase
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
  rw [allScaledPair,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    Complex.norm_exp] at hh
  have hre : ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ)).re=realCenter n*(T-(|X|+|Y|)) := by simp
  rw [hre] at hh
  have hd : c ≤ ‖pairedMode ell hell n X Y T‖/g := by
    exact hh.trans ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (by ring))
  exact (le_div_iff₀ hg).mp hd

theorem actual_all_outside_pair_term_test (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) (N : ℕ) :
    ¬ Tendsto (pairedTail ell hell N X Y T) atTop (𝓝 0) := by
  obtain ⟨N0,c,hc,hb⟩ := actual_all_outside_pair_lower ell hell hX hY hT hphase
  intro ht
  have hsmall := ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hc))
  have hlarge : ∀ᶠ j : ℕ in atTop, c ≤ ‖pairedTail ell hell N X Y T j‖ := by
    filter_upwards [eventually_ge_atTop N0] with j hj
    exact hb (N+j) (by omega)
  obtain ⟨j,hj,hj'⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hj') hj

/-- Ordinary natural-order partial sums, not merely unconditional
Summable, fail in the strict outside noncancelling phase domain. -/
theorem actual_all_paired_strict_outside (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) (N : ℕ) :
    ¬ ∃ L : ℂ, Tendsto (pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  exact actual_all_outside_pair_term_test ell hell hX hY hT hphase N
    (horizon_modes_ordered_term_test hL)

end RWZ.PhysicalQNMPaired
