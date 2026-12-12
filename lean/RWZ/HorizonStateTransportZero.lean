import RWZ.HorizonStateBounds
import RWZ.HorizonLowerPropagationComparison

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Exact max-norm/energy conversion with the correct square-root rate. -/
theorem horizon_state_transport_norm_of_energy (v w : RadialState) (E : ℝ)
    (he : horizonLowerEnergy w.1 w.2 ≤ horizonLowerEnergy v.1 v.2*Real.exp (2*E)) :
    ‖w‖ ≤ sqrt 2*‖v‖*Real.exp E := by
  have hb : ‖w‖^2 ≤ 2*‖v‖^2*Real.exp (2*E) := by
    calc
      _ ≤ horizonLowerEnergy w.1 w.2 := (horizon_monodromy_pair_energy w).1
      _ ≤ horizonLowerEnergy v.1 v.2*Real.exp (2*E) := he
      _ ≤ _ := mul_le_mul_of_nonneg_right (horizon_monodromy_pair_energy v).2 (Real.exp_pos _).le
  have hsq : (sqrt 2*‖v‖*Real.exp E)^2 = 2*‖v‖^2*Real.exp (2*E) := by
    rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2),pow_two (Real.exp E),←Real.exp_add]
    congr 2
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsq]
  exact hb

noncomputable def horizonStateTransportZeroConstant (K : ℝ) : ℝ :=
  sqrt 2*horizonStateBoundsConstant K*Real.exp (9/8)

theorem horizon_state_transport_zero_constant_positive (K : ℝ) :
    0 < horizonStateTransportZeroConstant K := by
  unfold horizonStateTransportZeroConstant
  exact mul_pos (mul_pos (sqrt_pos.2 (by norm_num)) (horizon_state_bounds_constant_positive K)) (Real.exp_pos _)

/-- Exact collar-to-zero geometry. The potential cost uses R>=4Q and
the free cost uses abs(Re s)<=R, with no loss depending on the angle. -/
theorem horizon_state_transport_zero_geometry (s : ℂ) (hs : s ≠ 0) (Q : ℝ)
    (hQ : 0 ≤ Q) (hlarge : 4*Q ≤ ‖s‖) :
    |s.re| *(0-(-1/‖s‖))+Q/(2*‖s‖) ≤ (9/8:ℝ) := by
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hf : |s.re|/‖s‖ ≤ 1 := (div_le_one hR).mpr (Complex.abs_re_le_norm s)
  have hp : Q/(2*‖s‖) ≤ (1/8:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hid : |s.re| *(0-(-1/‖s‖)) = |s.re|/‖s‖ := by ring
  rw [hid]
  linarith

/-- First physical milestone: actual uniform normalized state at X=0. -/
theorem horizon_state_transport_zero_physical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
      horizonStateBoundsCutoff p ell ≤ ‖s‖ →
      ‖horizonFloquetCanonicalState p ell hell s s 0‖ ≤ horizonStateTransportZeroConstant K := by
  obtain ⟨K,hK,hb⟩ := horizon_state_bounds_physical_collar p ell hell
  refine ⟨K,hK,?_⟩
  intro n s hs hre hlarge
  have hs0 := horizon_arc_circle_nonzero n s hs
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  let d := horizonArcExpansion p ell hell
  let v := horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)
  let w := horizonFloquetCanonicalState p ell hell s s 0
  let E := |s.re| *(0-(-1/‖s‖))+potentialMass d.V/(2*‖s‖)
  have he := horizon_lower_canonical_energy_growth d
    (horizon_state_bounds_expansion_integrable p ell hell) hs0 (-1/‖s‖) 0 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg s))
  have he' : horizonLowerEnergy w.1 w.2 ≤ horizonLowerEnergy v.1 v.2*Real.exp (2*E) := by
    convert he using 1
    dsimp only [E]
    congr 2
    field_simp
    <;> ring
  have hn := horizon_state_transport_norm_of_energy v w E he'
  have hQ : 4*potentialMass (physicalPotential p ell) ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlarge
  have hE : E ≤ (9/8:ℝ) := by
    apply horizon_state_transport_zero_geometry s hs0 _ (integral_nonneg fun x => abs_nonneg _) _
    simpa only [d,horizon_state_bounds_expansion_potential] using hQ
  apply hn.trans
  unfold horizonStateTransportZeroConstant
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hb n s hs hre hlarge) (sqrt_nonneg _))
    (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le
      (mul_nonneg (sqrt_nonneg _) (horizon_state_bounds_constant_positive K).le)

theorem horizon_state_transport_zero_eventual (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
        ‖horizonFloquetCanonicalState p ell hell s s 0‖ ≤ C := by
  obtain ⟨K,hK,hb⟩ := horizon_state_transport_zero_physical p ell hell
  obtain ⟨J0,hJ⟩ := Filter.eventually_atTop.mp
    (good_radius_atTop.eventually_ge_atTop (horizonStateBoundsCutoff p ell))
  refine ⟨horizonStateTransportZeroConstant K,horizon_state_transport_zero_constant_positive K,J0,?_⟩
  intro n hn s hs hre
  exact hb n s hs hre (by rw [hs]; exact hJ n hn)

theorem horizon_state_transport_zero_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
        ‖canonicalHorizon (horizonArcExpansion p ell hell) s 0‖ ≤ C ∧
        ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) 0/s‖ ≤ C := by
  obtain ⟨C,hC,J0,hb⟩ := horizon_state_transport_zero_eventual p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro n hn s hs hre
  have ht := hb n hn s hs hre
  exact ⟨(norm_fst_le (horizonFloquetCanonicalState p ell hell s s 0)).trans ht,
    (norm_snd_le (horizonFloquetCanonicalState p ell hell s s 0)).trans ht⟩

end RWZ
