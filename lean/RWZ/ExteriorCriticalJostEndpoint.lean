import RWZ.ExteriorCriticalJostPartial

namespace RWZ.ExteriorJost
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem critical_actual_unit_rows (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ (h δ : ℝ) (s : ℂ),
      0 < h → h ≤ b → 0 < δ → s ≠ 0 → 0 ≤ (damping s 1).re →
      ‖outgoingJost .axial ell h 1 s (Real.pi+δ)/
          Complex.exp (-s*exteriorRayPoint h 0 1 (Real.pi+δ))-1‖ ≤
        Real.exp (K/(‖s‖*δ))*(K/(‖s‖*δ)) ∧
      ‖outgoingPrime .axial ell h 1 s (Real.pi+δ)/
          (-s*Complex.exp (-s*exteriorRayPoint h 0 1 (Real.pi+δ)))-1‖ ≤
        2*Real.exp (K/(‖s‖*δ))*(K/(‖s‖*δ)) := by
  obtain ⟨b,K,hb,hK,hbound⟩ := critical_tail_past_mass ell hell
  refine ⟨b,K,hb,hK,?_⟩
  intro h δ s hh hhb hδ hs hd
  have hi := ray_potential_integrable .axial ell hell (h:=h) (σ:=1) hh (Or.inl rfl)
  have hc := ray_potential_continuous .axial ell hell hh 1
  have hz := damping_ne_zero (σ:=1) hs (Or.inl rfl)
  have ht := point_normalized_state_error hd hz hi hc (-(Real.pi+δ))
  rw [damping_norm s (σ:=1) (Or.inl rfl)] at ht
  let M := pastMass (rayPotential .axial ell h 1) (-(Real.pi+δ))
  have hm : 0 ≤ M/‖s‖ := div_nonneg (partial_nonneg _ _) (norm_nonneg _)
  have hcost : M/‖s‖ ≤ K/(‖s‖*δ) := by
    exact (div_le_div_of_nonneg_right (hbound h δ hh hhb hδ) (norm_nonneg s)).trans_eq (by ring)
  have hprod : Real.exp (M/‖s‖)*(M/‖s‖) ≤ Real.exp (K/(‖s‖*δ))*(K/(‖s‖*δ)) :=
    mul_le_mul (Real.exp_le_exp.mpr hcost) hcost hm (Real.exp_pos _).le
  constructor
  · rw [outgoing_value_formula,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    exact ht.1.trans hprod
  · rw [outgoing_prime_formula .axial ell h 1 (Real.pi+δ) s hs (Or.inl rfl),
      mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))]
    apply ht.2.trans
    nlinarith only [hprod]

/-- Both actual endpoint rows have an O(R^-1/2) error, uniformly in the
allowed vertical damping halfplane. R is a norm, not a fitted parameter. -/
theorem critical_actual_sqrt_error (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      R0 ≤ R → ‖s‖ = R → 0 ≤ (damping s 1).re →
      ‖outgoingJost .axial ell (1/R) 1 s (Real.pi+1/Real.sqrt R)/
          Complex.exp (-s*exteriorRayPoint (1/R) 0 1 (Real.pi+1/Real.sqrt R))-1‖ ≤ C/Real.sqrt R ∧
      ‖outgoingPrime .axial ell (1/R) 1 s (Real.pi+1/Real.sqrt R)/
          (-s*Complex.exp (-s*exteriorRayPoint (1/R) 0 1 (Real.pi+1/Real.sqrt R)))-1‖ ≤ C/Real.sqrt R := by
  obtain ⟨b,K,hb,hK,hrows⟩ := critical_actual_unit_rows ell hell
  let R0 := max 1 (1/b)
  let C := 2*Real.exp K*K
  refine ⟨R0,C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R s hR hs hd
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRb : 1/b ≤ R := (le_max_right _ _).trans hR
  have hh : 0 < 1/R := by positivity
  have hhb : 1/R ≤ b := (div_le_iff₀ hRp).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ hb).mp hRb)
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRp
  have hδ : 0 < 1/Real.sqrt R := by positivity
  have hs0 : s ≠ 0 := by intro he; rw [he,norm_zero] at hs; linarith
  have ht := hrows (1/R) (1/Real.sqrt R) s hh hhb hδ hs0 hd
  have hcost : K/(‖s‖*(1/Real.sqrt R)) = K/Real.sqrt R := by
    rw [hs]
    have hsq := Real.sq_sqrt hRp.le
    field_simp
  rw [hcost] at ht
  have hsqrt1 : 1 ≤ Real.sqrt R := by
    simpa using Real.sqrt_le_sqrt hR1
  have he : Real.exp (K/Real.sqrt R) ≤ Real.exp K :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hsqrt).mpr (by nlinarith only [hK,hsqrt1]))
  have hmul := mul_le_mul_of_nonneg_right he (div_nonneg hK.le hsqrt.le)
  constructor
  · apply ht.1.trans
    dsimp [C]
    have hp : 0 ≤ Real.exp K*K/Real.sqrt R := by positivity
    calc
      _ ≤ Real.exp K*K/Real.sqrt R := hmul.trans_eq (by ring)
      _ ≤ (Real.exp K*K/Real.sqrt R)+(Real.exp K*K/Real.sqrt R) := le_add_of_nonneg_right hp
      _ = _ := by ring
  · apply ht.2.trans
    dsimp [C]
    have hm := mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ = 2*(Real.exp (K/Real.sqrt R)*(K/Real.sqrt R)) := by ring
      _ ≤ 2*(Real.exp K*(K/Real.sqrt R)) := hm
      _ = _ := by ring

end RWZ.ExteriorJost
