import RWZ.ExteriorMatchingEndpointSeed

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex

theorem descent_subinterval_integral_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h B sig : ℝ) (s : ℂ) (T : ℝ),
      0 < h → h ≤ 1 → 0 ≤ B → (sig = 1 ∨ sig = -1) → 0 ≤ T → T ≤ B →
      (∫ t in (0:ℝ)..T, ‖ExteriorCollar.descentWeight p ell h B sig s t‖) ≤ C/(‖s‖*h) := by
  obtain ⟨C,hC,hb⟩ := ExteriorCollar.descent_weight_integral_bound p ell hell
  refine ⟨C,hC,?_⟩
  intro h B sig s T hh hh1 hB hsig hT hTB
  have hc := (ExteriorCollar.descent_weight_continuous p ell hell hh B sig s).norm
  have hi : IntegrableOn (fun t => ‖ExteriorCollar.descentWeight p ell h B sig s t‖) (Ioc (0:ℝ) B) :=
    (hc.intervalIntegrable 0 B).1
  apply le_trans ?_ (hb h B sig s hh hh1 hB hsig)
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hB]
  exact setIntegral_mono_set hi (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun t ht => ⟨ht.1,ht.2.trans hTB⟩))

open ExteriorCollar

theorem descent_subinterval_energy (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : farHeight < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R sig : ℝ) (s : ℂ) (T : ℝ),
      8*(a+1) ≤ R → (sig = 1 ∨ sig = -1) → ‖s+(R:ℂ)‖ ≤ a → 0 ≤ T → T ≤ B →
      horizonLowerEnergy (descentState p ell (1/R) B (collarTilt a R) sig s T).1
        (descentState p ell (1/R) B (collarTilt a R) sig s T).2 ≤ K := by
  obtain ⟨C,hC,hfar⟩ := far_state_bound p ell hell
  obtain ⟨D,hD,hvert⟩ := descent_subinterval_integral_bound p ell hell
  let M := Real.exp C*(1+C)
  let K := 2*(Real.exp (2+a*B))^2*M^2*Real.exp (2*a*B+2*D)
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro R sig s T hR hsig hs hT hTB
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
  have hv := (hvert (1/R) B sig s T hh hh1 hB0.le hsig hT hTB).trans
    (collar_disk_mass_ratio ha hR hs hB hD.le).2
  have hg : 2*|(descentK s sig).re| * T+
      (∫ t in (0:ℝ)..T, ‖descentWeight p ell (1/R) B sig s t‖) ≤ 2*a*B+2*D := by
    rw [descent_k_real_bound hsig]
    have hm := mul_le_mul him hTB hT ha.le
    linarith
  exact (descent_energy p ell hell hh hT B (collarTilt a R) sig s).trans
    (mul_le_mul hinit (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
      (by positivity : 0 ≤ 2*(Real.exp (2+a*B))^2*M^2))


theorem descent_subinterval_state_bound (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : farHeight < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ) (s : ℂ) (T : ℝ),
      8*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a → 0 ≤ T → T ≤ B →
      ‖descentState .axial ell (1/R) B (collarTilt a R) 1 s T‖ ≤ M := by
  obtain ⟨K,hK,hb⟩ := descent_subinterval_energy .axial ell hell ha hB
  refine ⟨K+1,by positivity,?_⟩
  intro R s T hR hs hT hTB
  have he := hb R 1 s T hR (Or.inl rfl) hs hT hTB
  simp only [horizonLowerEnergy,Complex.normSq_eq_norm_sq] at he
  change max ‖(descentState .axial ell (1/R) B (collarTilt a R) 1 s T).1‖
    ‖(descentState .axial ell (1/R) B (collarTilt a R) 1 s T).2‖ ≤ K+1
  apply max_le <;> nlinarith [norm_nonneg (descentState .axial ell (1/R) B (collarTilt a R) 1 s T).1,
    norm_nonneg (descentState .axial ell (1/R) B (collarTilt a R) 1 s T).2,
    sq_nonneg ‖(descentState .axial ell (1/R) B (collarTilt a R) 1 s T).1‖,
    sq_nonneg ‖(descentState .axial ell (1/R) B (collarTilt a R) 1 s T).2‖]

end RWZ.ExteriorMatchingEndpoint
