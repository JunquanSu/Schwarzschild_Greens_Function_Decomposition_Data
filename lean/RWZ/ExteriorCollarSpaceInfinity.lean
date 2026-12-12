import RWZ.ExteriorCollarSpaceDecay

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

theorem horizontal_mass_atTop (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {B eta sig : ℝ} (hB : farHeight < B) (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) :
    Tendsto (fun h => ExteriorJost.mass (spatialPotential p ell (base h B sig) eta sig)) atTop (𝓝 0) := by
  obtain ⟨R,C,hR,hC,hb⟩ := spatial_large_real_mass p ell hell
  have ht : Tendsto (fun h : ℝ => C/h) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun h => ExteriorJost.mass_nonneg _))
    ((eventually_ge_atTop R).mono (fun h hh => hb h B eta sig hh hB heta hsig)) ht

theorem horizontal_envelope_atTop (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {B eta sig : ℝ} {s : ℂ} (hB : farHeight < B) (heta : |eta| ≤ 1/4)
    (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0) (hd : 0 ≤ (damping s eta sig).re) :
    Tendsto (fun h => ExteriorJost.envelope (spatialPotential p ell (base h B sig) eta sig)
      (damping s eta sig) 0) atTop (𝓝 1) := by
  let z := damping s eta sig
  have hz := damping_ne_zero (eta := eta) hs hsig
  have hM := (horizontal_mass_atTop p ell hell hB heta hsig).div_const ‖z‖
  simp only [zero_div] at hM
  have hE := ((Real.continuous_exp.tendsto 0).comp hM).mul hM
  simp only [Real.exp_zero,mul_zero] at hE
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun h => norm_nonneg _)) _ hE
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  have hi := spatial_potential_integrable p ell hell (base_mem_domain hh hB hsig) heta hsig
  have hc := spatial_potential_continuous p ell hell (base_mem_domain hh hB hsig) heta hsig
  have hb := ExteriorJost.envelope_error hd hz hi hc 0
  apply hb.trans
  have hm := mul_le_mul_of_nonneg_left (ExteriorJost.partial_le hi 0)
    (show 0 ≤ Real.exp (ExteriorJost.mass (spatialPotential p ell (base h B sig) eta sig)/‖z‖)/‖z‖ by positivity)
  exact hm.trans_eq (by dsimp only [Function.comp_def,z]; ring)

theorem horizontal_flux_atTop (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {B eta sig : ℝ} {s : ℂ} (hB : farHeight < B) (heta : |eta| ≤ 1/4)
    (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0) (hd : 0 ≤ (damping s eta sig).re) :
    Tendsto (fun h => ExteriorJost.flux (spatialPotential p ell (base h B sig) eta sig)
      (damping s eta sig) 0/damping s eta sig) atTop (𝓝 0) := by
  let z := damping s eta sig
  have hz := damping_ne_zero (eta := eta) hs hsig
  have hM := (horizontal_mass_atTop p ell hell hB heta hsig).div_const ‖z‖
  simp only [zero_div] at hM
  have hE := ((Real.continuous_exp.tendsto 0).comp hM).mul hM
  simp only [Real.exp_zero,mul_zero] at hE
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hE
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  have hi := spatial_potential_integrable p ell hell (base_mem_domain hh hB hsig) heta hsig
  have hc := spatial_potential_continuous p ell hell (base_mem_domain hh hB hsig) heta hsig
  have hb := (ExteriorJost.flux_bound hd hz hi hc 0).trans
    (mul_le_mul_of_nonneg_left (ExteriorJost.partial_le hi 0) (Real.exp_pos _).le)
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hb (norm_nonneg _)).trans_eq (by dsimp only [Function.comp_def,z]; ring)

/-- Both reciprocal normalized spatial rows tend to one on an actual
horizontal line. Uniqueness below is used ONLY when Re s is positive. -/
theorem horizontal_unit_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {B eta sig : ℝ} {s : ℂ} (hB : farHeight < B) (heta : |eta| ≤ 1/4)
    (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0) (hd : 0 ≤ (damping s eta sig).re) :
    Tendsto (fun h => spatialJost p ell eta sig s (base h B sig)/Complex.exp (-s*base h B sig)) atTop (𝓝 1) ∧
    Tendsto (fun h => deriv (spatialJost p ell eta sig s) (base h B sig)/(-s*Complex.exp (-s*base h B sig))) atTop (𝓝 1) := by
  have hF := horizontal_envelope_atTop p ell hell hB heta hsig hs hd
  have hG := horizontal_flux_atTop p ell hell hB heta hsig hs hd
  constructor
  · apply hF.congr'
    filter_upwards [] with h
    simp only [spatialJost,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · have ht := hF.add hG
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    rw [far_spatial_prime p ell hell (base_mem_domain hh hB hsig) heta hsig hs hd,
      far_prime_formula p ell h B eta sig 0 s hs hsig]
    have hx : point h B eta sig 0 = base h B sig := by simp [point,base]
    simp only [hx,mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _)),
      farEnvelope,farFlux,spatial_potential_at_base,neg_zero]

end RWZ.ExteriorCollar
