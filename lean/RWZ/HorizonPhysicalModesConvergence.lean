import RWZ.HorizonPhysicalModesEndpoint

namespace RWZ
open Real Filter Finset
open scoped Topology

/-- Absolute convergence in the strict exponential domain, for both actual
physical parity families, without a summability/asymptotic premise. -/
theorem horizon_physical_modes_strict (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : X+Y+eps*T < 0) :
    Summable (fun n => ‖horizonPhysicalMode p ell (n+1) X Y eps T‖) := by
  let a := (X+Y+eps*T)/2
  have ha : a < 0 := by dsimp [a]; linarith
  have hs := (exponential_series (-a) (by linarith)).mul_left (‖horizonModeKappa p‖+1)
  have hcomplex : Summable (fun n => horizonPhysicalMode p ell (n+1) X Y eps T) := by
    apply Summable.of_norm_bounded_eventually_nat _ hs
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (horizon_physical_mode_norm p ell hell X Y eps T),
      (tendsto_add_atTop_nat 1).eventually (horizon_mode_amplitude_two_sided p ell hell X Y)]
      with n he hb
    rw [he]
    have hdiv : ‖horizonModeAmplitude p ell (n+1) X Y‖/((n+1:ℕ):ℝ) ≤
        ‖horizonModeKappa p‖+1 :=
      (div_le_self (norm_nonneg _) (by norm_num)).trans hb.2
    have hexp : exp (a*((n+1:ℕ):ℝ)) ≤ exp (a*(n:ℝ)) := by
      apply exp_le_exp.mpr
      push_cast
      linarith
    have hm := mul_le_mul hdiv hexp (exp_pos _).le (by positivity : 0 ≤ ‖horizonModeKappa p‖+1)
    simpa only [neg_neg] using hm
  exact hcomplex.norm

/-- Lower bound outside the exponential domain. It uses only exp(x)>=x+1,
so no numerical root fit or growth-rate assumption is hidden in the test. -/
theorem horizon_physical_modes_exterior_lower (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : 0 < X+Y+eps*T) :
    ∀ᶠ n : ℕ in atTop,
      ‖horizonModeKappa p‖*(X+Y+eps*T)/4 ≤
        ‖horizonPhysicalMode p ell (n+1) X Y eps T‖ := by
  let a := (X+Y+eps*T)/2
  have ha : 0 < a := by dsimp [a]; linarith
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (horizon_physical_mode_norm p ell hell X Y eps T),
    (tendsto_add_atTop_nat 1).eventually (horizon_mode_amplitude_two_sided p ell hell X Y)]
    with n he hb
  rw [he]
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hexp : a*((n+1:ℕ):ℝ) ≤ exp (a*((n+1:ℕ):ℝ)) := by
    linarith [add_one_le_exp (a*((n+1:ℕ):ℝ))]
  calc
    _ = (‖horizonModeKappa p‖/2/((n+1:ℕ):ℝ))*(a*((n+1:ℕ):ℝ)) := by
      dsimp [a]; field_simp; ring
    _ ≤ (‖horizonModeKappa p‖/2/((n+1:ℕ):ℝ))*exp (a*((n+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hb.1 hn.le) (exp_pos _).le

theorem horizon_physical_modes_fail_term_test (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : 0 < X+Y+eps*T) :
    ¬ Tendsto (fun n => horizonPhysicalMode p ell (n+1) X Y eps T) atTop (𝓝 0) := by
  intro ht
  have hpos : 0 < ‖horizonModeKappa p‖*(X+Y+eps*T)/4 :=
    div_pos (mul_pos (horizon_mode_kappa_pos p) hgap) (by norm_num)
  have hsmall := ht.norm.eventually (gt_mem_nhds (by
    simpa only [norm_zero] using hpos))
  have hh := (hsmall.and (horizon_physical_modes_exterior_lower p ell hell X Y eps T hgap)).exists
  obtain ⟨n,hn,hn'⟩ := hh
  exact (not_lt_of_ge hn') hn

/-- Ordered partial-sum convergence always forces the summands to zero.
This lemma does not conflate ordinary convergence with unconditional Summable. -/
theorem horizon_modes_ordered_term_test {f : ℕ → ℂ} {l : ℂ}
    (h : Tendsto (fun n => ∑ j ∈ range n, f j) atTop (𝓝 l)) :
    Tendsto f atTop (𝓝 0) := by
  have hh := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self] using hh

theorem horizon_physical_modes_exterior_diverge (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : 0 < X+Y+eps*T) :
    ¬ ∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p ell (j+1) X Y eps T) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  exact horizon_physical_modes_fail_term_test p ell hell X Y eps T hgap
    (horizon_modes_ordered_term_test hl)

end RWZ
