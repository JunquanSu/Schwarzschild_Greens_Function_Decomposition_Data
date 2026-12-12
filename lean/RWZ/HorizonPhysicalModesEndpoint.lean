import RWZ.HorizonPhysicalModesBounds

namespace RWZ
open Real Filter Finset
open scoped Topology

noncomputable def horizonModeHarmonic (p : Parity) (n : ℕ) : ℂ :=
  (-1:ℂ)^(n+1)*horizonModeKappa p/((n+1:ℕ):ℂ)

/-- The proved inverse-root numerator error yields the summable 3/2 power.
No asymptotic or summability statement is assumed here. -/
theorem horizon_physical_endpoint_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : X+Y+eps*T = 0) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ n : ℕ in atTop,
      ‖horizonPhysicalMode p ell (n+1) X Y eps T-horizonModeHarmonic p n‖ ≤
        E/((n:ℝ)+1)^(3/2:ℝ) := by
  obtain ⟨E,hE,he⟩ := horizon_mode_amplitude_error p ell hell X Y
  refine ⟨E,hE,?_⟩
  have hlarg : ∀ᶠ n : ℕ in atTop, 2*potentialMass (physicalPotential p ell) < (n:ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop).eventually_gt_atTop _
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he,
    hlarg] with n hn hl
  have hlarge : potentialMass (physicalPotential p ell) < ((n+1:ℕ):ℝ)/2 := by
    push_cast; linarith
  rw [horizon_physical_mode_reduction p ell hell (n+1) (by omega) hlarge,
    hgap,mul_zero,zero_div,exp_zero,Complex.ofReal_one,mul_one]
  have hr : horizonModeAmplitude p ell (n+1) X Y/((n+1:ℕ):ℂ)-horizonModeHarmonic p n =
      (horizonModeAmplitude p ell (n+1) X Y-(-1:ℂ)^(n+1)*horizonModeKappa p)/((n+1:ℕ):ℂ) := by
    unfold horizonModeHarmonic; ring
  rw [hr,norm_div,Complex.norm_natCast]
  have hd : ((n:ℝ)+1)^(3/2:ℝ) = sqrt ((n:ℝ)+1)*((n:ℝ)+1) := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, rpow_add (by positivity),← sqrt_eq_rpow,rpow_one]
  calc
    _ ≤ (E/sqrt ((n+1:ℕ):ℝ))/((n+1:ℕ):ℝ) :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by rw [div_div,hd]; norm_cast

theorem horizon_physical_endpoint_remainder_summable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : X+Y+eps*T = 0) :
    Summable (fun n => horizonPhysicalMode p ell (n+1) X Y eps T-horizonModeHarmonic p n) := by
  obtain ⟨E,hE,he⟩ := horizon_physical_endpoint_error p ell hell X Y eps T hgap
  have hmodel : Summable (fun n : ℕ => E/((n:ℝ)+1)^(3/2:ℝ)) := by
    have hs := (summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num))
    simpa [Nat.cast_add,Nat.cast_one,mul_one_div] using
      ((summable_nat_add_iff 1).mpr hs).mul_left E
  exact Summable.of_norm_bounded_eventually_nat _ hmodel he

/-- Ordered (not unconditional) convergence of the complex harmonic model. -/
theorem horizon_mode_harmonic_ordered (p : Parity) :
    ∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, horizonModeHarmonic p j) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := alternating_harmonic_converges
  refine ⟨-(l:ℂ)*horizonModeKappa p, ?_⟩
  have ht := ((Complex.continuous_ofReal.tendsto l).comp hl).neg.mul_const (horizonModeKappa p)
  simp only [Function.comp_def] at ht
  convert ht using 1
  ext n
  simp only [horizonModeHarmonic,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_add,
    Complex.ofReal_natCast,pow_succ,Finset.sum_mul,Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  ring

/-- Natural integer order converges at the actual equality point. -/
theorem horizon_physical_endpoint_ordered (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : X+Y+eps*T = 0) :
    ∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n,
      horizonPhysicalMode p ell (j+1) X Y eps T) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := horizon_mode_harmonic_ordered p
  let e := fun n => horizonPhysicalMode p ell (n+1) X Y eps T-horizonModeHarmonic p n
  have he : Summable e := horizon_physical_endpoint_remainder_summable p ell hell X Y eps T hgap
  refine ⟨l+∑' n, e n, ?_⟩
  convert hl.add he.hasSum.tendsto_sum_nat using 1
  ext n
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [e]
  ring

/-- The actual endpoint is not absolutely convergent. This is a direct lower
comparison with the divergent harmonic series, including both parity signs. -/
theorem horizon_physical_endpoint_not_absolute (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y eps T : ℝ) (hgap : X+Y+eps*T = 0) :
    ¬ Summable (fun n => ‖horizonPhysicalMode p ell (n+1) X Y eps T‖) := by
  intro habs
  have hs : Summable (fun n : ℕ => (‖horizonModeKappa p‖/2)/((n:ℝ)+1)) := by
    apply Summable.of_norm_bounded_eventually_nat _ habs
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (horizon_physical_mode_norm p ell hell X Y eps T),
      (tendsto_add_atTop_nat 1).eventually (horizon_mode_amplitude_two_sided p ell hell X Y)]
      with n he hb
    simp only [hgap,zero_div,zero_mul,exp_zero,mul_one] at he
    rw [he,Real.norm_of_nonneg (by positivity)]
    simpa only [Nat.cast_add,Nat.cast_one] using
      div_le_div_of_nonneg_right hb.1 (by positivity : (0:ℝ) ≤ ((n+1:ℕ):ℝ))
  have hκ : ‖horizonModeKappa p‖/2 ≠ 0 := ne_of_gt (half_pos (horizon_mode_kappa_pos p))
  have hs' : Summable (fun n : ℕ => 1/((n:ℝ)+1)) := by
    have he (n : ℕ) : (‖horizonModeKappa p‖/2)⁻¹*((‖horizonModeKappa p‖/2)/((n:ℝ)+1)) =
        1/((n:ℝ)+1) := by
      field_simp [ne_of_gt (horizon_mode_kappa_pos p)]
    simpa only [he] using hs.mul_left (‖horizonModeKappa p‖/2)⁻¹
  exact ((summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hs')

end RWZ
