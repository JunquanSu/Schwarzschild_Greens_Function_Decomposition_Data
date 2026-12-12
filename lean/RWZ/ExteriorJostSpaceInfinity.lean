import RWZ.ExteriorJostSpaceODE

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Complex
open scoped Topology

theorem real_mass_atTop (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun h => mass (rayPotential p ell h σ)) atTop (𝓝 0) := by
  obtain ⟨R,C,hR,hC,hb⟩ := large_real_total_mass p ell hell
  have ht : Tendsto (fun h : ℝ => C/h) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun h => mass_nonneg (rayPotential p ell h σ)))
    ((eventually_ge_atTop R).mono (fun h hh => hb h σ hh hσ)) ht

theorem real_envelope_atTop (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun h => rayEnvelope p ell h σ s 0) atTop (𝓝 1) := by
  let z := damping s σ
  have hz := damping_ne_zero hs hσ
  have hM := (real_mass_atTop p ell hell hσ).div_const ‖z‖
  simp only [zero_div] at hM
  have hE := ((Real.continuous_exp.tendsto 0).comp hM).mul hM
  simp only [Real.exp_zero,mul_zero] at hE
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun h => norm_nonneg _)) _ hE
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hb := envelope_error hd hz hi hc 0
  change ‖envelope (rayPotential p ell h σ) z (-0)-1‖ ≤ _
  simp only [neg_zero]
  apply hb.trans
  have hm := mul_le_mul_of_nonneg_left (partial_le hi 0)
    (show 0 ≤ Real.exp (mass (rayPotential p ell h σ)/‖z‖)/‖z‖ by positivity)
  exact hm.trans_eq (by dsimp only [Function.comp_def,z]; ring)

theorem real_flux_atTop (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun h => rayFlux p ell h σ s 0/damping s σ) atTop (𝓝 0) := by
  let z := damping s σ
  have hz := damping_ne_zero hs hσ
  have hM := (real_mass_atTop p ell hell hσ).div_const ‖z‖
  simp only [zero_div] at hM
  have hE := ((Real.continuous_exp.tendsto 0).comp hM).mul hM
  simp only [Real.exp_zero,mul_zero] at hE
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hE
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hb := (flux_bound hd hz hi hc 0).trans
    (mul_le_mul_of_nonneg_left (partial_le hi 0) (Real.exp_pos _).le)
  change ‖flux (rayPotential p ell h σ) z (-0)/z‖ ≤ _
  rw [neg_zero,norm_div]
  exact (div_le_div_of_nonneg_right hb (norm_nonneg _)).trans_eq (by dsimp only [Function.comp_def,z]; ring)

/-- Both actual outgoing unit limits on the positive real axis. These
limits alone do not imply uniqueness when Re s<=0. -/
theorem spatial_real_unit_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun h : ℝ => spatialJost p ell σ s (h:ℂ)/Complex.exp (-s*(h:ℂ))) atTop (𝓝 1) ∧
    Tendsto (fun h : ℝ => deriv (spatialJost p ell σ s) (h:ℂ)/(-s*Complex.exp (-s*(h:ℂ)))) atTop (𝓝 1) := by
  have hF := real_envelope_atTop p ell hell hσ hs hd
  have hG := real_flux_atTop p ell hell hσ hs hd
  constructor
  · apply hF.congr'
    filter_upwards [] with h
    simp only [spatialJost,base_potential_real,rayEnvelope,neg_zero,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · have ht := hF.add hG
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    have he := (spatial_jost_derivative_ray p ell hell hh hσ hs hd 0).deriv
    have hx : exteriorRayPoint h 0 σ 0 = (h:ℂ) := by simp [exteriorRayPoint]
    rw [hx] at he
    rw [he,outgoing_prime_formula p ell h σ 0 s hs hσ,hx]
    simp only [mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))]

end RWZ.ExteriorJost
