import RWZ.ExteriorCollarDiskControls

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex

theorem energy_from_normalized_rows {f fp E s : ℂ} {M : ℝ}
    (hs : s ≠ 0) (hE : E ≠ 0) (hM : 0 ≤ M)
    (hf : ‖f/E‖ ≤ M) (hp : ‖fp/(-s*E)‖ ≤ M) :
    horizonLowerEnergy f (fp/(-s)) ≤ 2*‖E‖^2*M^2 := by
  have hf' : ‖f‖ ≤ ‖E‖*M := by
    calc
      _ = ‖E‖*‖f/E‖ := by rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hE]
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
  have hp' : ‖fp/(-s)‖ ≤ ‖E‖*M := by
    calc
      _ = ‖E‖*‖fp/(-s*E)‖ := by
        rw [norm_div,norm_div,norm_mul,norm_neg]
        field_simp [norm_ne_zero_iff.mpr hE,norm_ne_zero_iff.mpr hs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hff := pow_le_pow_left₀ (norm_nonneg f) hf' 2
  have hpp := pow_le_pow_left₀ (norm_nonneg (fp/(-s))) hp' 2
  simp only [horizonLowerEnergy,Complex.normSq_eq_norm_sq]
  nlinarith

/-- Actual entire-disk bound, uniform in R. All h/eta geometry stays
fixed while s ranges over this disk; no incidence or matching bound is
an input. K depends on the fixed width, starting height, ell and parity. -/
theorem collar_endpoint_energy (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : farHeight < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R sig : ℝ) (s : ℂ),
      8*(a+1) ≤ R → (sig = 1 ∨ sig = -1) → ‖s+(R:ℂ)‖ ≤ a →
      horizonLowerEnergy (descentState p ell (1/R) B (collarTilt a R) sig s B).1
        (descentState p ell (1/R) B (collarTilt a R) sig s B).2 ≤ K := by
  obtain ⟨C,hC,hfar⟩ := far_state_bound p ell hell
  obtain ⟨D,hD,hvert⟩ := descent_weight_integral_bound p ell hell
  let M := Real.exp C*(1+C)
  let K := 2*(Real.exp (2+a*B))^2*M^2*Real.exp (2*a*B+2*D)
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro R sig s hR hsig hs
  obtain ⟨hR0,_,heta,hh,hh1⟩ := collar_tilt_control ha hR
  obtain ⟨_,hs0,him,_,_⟩ := collar_disk_frequency_control ha hR hs
  have hB0 : 0 < B := by linarith [far_height_large]
  have haray := collar_disk_admissible ha hR hB.le hsig
  have hd : 0 ≤ (damping s (collarTilt a R) sig).re :=
    le_trans (by norm_num : (0:ℝ) ≤ 1) (collar_disk_damping ha hR hsig hs)
  have hr := hfar (1/R) B (collarTilt a R) sig s 0 haray hs0 hd
  have hratio := (collar_disk_mass_ratio ha hR hs hB hC.le).1
  have he := Real.exp_le_exp.mpr hratio
  have hrows : ‖farJost p ell (1/R) B (collarTilt a R) sig s 0/Complex.exp (-s*base (1/R) B sig)‖ ≤ M ∧
      ‖farPrime p ell (1/R) B (collarTilt a R) sig s 0/(-s*Complex.exp (-s*base (1/R) B sig))‖ ≤ M := by
    have hx : point (1/R) B (collarTilt a R) sig 0 = base (1/R) B sig := by simp [point,base]
    rw [hx] at hr
    refine ⟨hr.1.trans (he.trans ?_),hr.2.trans ?_⟩
    · exact le_mul_of_one_le_right (Real.exp_pos C).le (by linarith)
    · exact mul_le_mul he (add_le_add_left hratio 1)
        (by positivity) (Real.exp_pos _).le
  have hini := energy_from_normalized_rows hs0 (Complex.exp_ne_zero _) hM.le hrows.1 hrows.2
  have hphase := collar_phase_bound ha hR hs hB hsig
  have hinit : horizonLowerEnergy (farState p ell (1/R) B (collarTilt a R) sig s).1
      (farState p ell (1/R) B (collarTilt a R) sig s).2 ≤ 2*(Real.exp (2+a*B))^2*M^2 := by
    apply hini.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hphase 2) (by norm_num)) (sq_nonneg M)
  have hv := (hvert (1/R) B sig s hh hh1 hB0.le hsig).trans
    (collar_disk_mass_ratio ha hR hs hB hD.le).2
  have hg : 2*|(descentK s sig).re| * B+
      (∫ t in (0:ℝ)..B, ‖descentWeight p ell (1/R) B sig s t‖) ≤ 2*a*B+2*D := by
    rw [descent_k_real_bound hsig]
    have hm := mul_le_mul_of_nonneg_right him (by linarith : 0 ≤ 2*B)
    linarith
  exact (descent_energy p ell hell hh hB0.le B (collarTilt a R) sig s).trans
    (mul_le_mul hinit (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
      (by positivity : 0 ≤ 2*(Real.exp (2+a*B))^2*M^2))

end RWZ.ExteriorCollar
