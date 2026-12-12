import RWZ.QNMFirstCorrectionPhysical

namespace RWZ.QNMFirstCorrection
open ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Actual two canonical rows at fixed critical distance delta. The actual
outer mass is O(1/R), not O(1/sqrt R); no unit estimate is a premise. -/
theorem actual_fixed_gap_unit_error (ell : ℕ) (hell : 2 ≤ ell)
    {a B δ : ℝ} (ha : 0 < a) (hδ : 0<δ) (hδ1 : δ≤1)
    (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      R0 ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖(actualState ell a R B s (B-Real.pi-δ)).1/
        (initialPhase R B s*Complex.exp (ExteriorCollar.descentK s 1*((B-Real.pi-δ:ℝ):ℂ)))-1‖ ≤ C/R ∧
      ‖(actualState ell a R B s (B-Real.pi-δ)).2/
        (initialPhase R B s*Complex.exp (ExteriorCollar.descentK s 1*((B-Real.pi-δ:ℝ):ℂ)))-1‖ ≤ C/R := by
  have hBfar : ExteriorCollar.farHeight < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hBpi : Real.pi+1 ≤ B := by have hh := lt_of_le_of_lt (le_max_right _ _) hB; linarith
  obtain ⟨b,K,hb,hK,hmass⟩ := critical_descent_mass ell hell
  obtain ⟨C0,hC0,hseed⟩ := actual_far_seed ell hell
  obtain ⟨M,hM,hstate⟩ := descent_subinterval_state_bound ell hell ha hBfar
  let R0 := max (8*(a+1)) (1/b)
  let D := Real.exp (a*B)
  let J := Real.exp (a*B)*M*D/2
  let C := (1+Real.exp (2*a*B))*(C0+J*(2*K/δ))
  have hR0 : 0 < R0 := lt_of_lt_of_le (by positivity : 0 < 8*(a+1)) (le_max_left _ _)
  have hD : 0 < D := Real.exp_pos _
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R s hR hs
  have hR8 : 8*(a+1) ≤ R := (le_max_left _ _).trans hR
  have hRb : 1/b ≤ R := (le_max_right _ _).trans hR
  have hRp := (ExteriorCollar.collar_tilt_control ha hR8).1
  have hR1 : 1 ≤ R := by linarith
  have hT : 0≤B-Real.pi-δ := by linarith only [hBpi,hδ1]
  have hTB : B-Real.pi-δ≤B := by linarith [Real.pi_pos]
  let q := fun t => (actualState ell a R B s t).1
  let p := fun t => (actualState ell a R B s t).2
  let w := ExteriorCollar.descentWeight .axial ell (1/R) B 1 s
  let k := ExteriorCollar.descentK s 1
  let E := initialPhase R B s
  have hq (t : ℝ) : HasDerivAt q (k*p t) t := (actual_state_rows ell hell a B hRp s t).1
  have hp (t : ℝ) : HasDerivAt p (k*q t+w t*q t) t := (actual_state_rows ell hell a B hRp s t).2
  have hw : Continuous w := ExteriorCollar.descent_weight_continuous .axial ell hell
    (one_div_pos.mpr hRp) B 1 s
  have hqM (t : ℝ) (ht : t ∈ Icc 0 ((B-Real.pi-δ))) : ‖q t‖ ≤ M := by
    have hh := hstate R s t hR8 hs ht.1 (ht.2.trans hTB)
    exact (le_max_left _ _).trans hh
  have hk : |k.re| ≤ a := by
    rw [ExteriorCollar.descent_k_real_bound (Or.inl rfl)]
    exact (ExteriorCollar.collar_disk_frequency_control ha hR8 hs).2.2.1
  have hE : ‖E⁻¹‖ ≤ D := initial_phase_inverse_bound ha hR8 hBfar hs
  have hEn : E ≠ 0 := Complex.exp_ne_zero _
  have hse := hseed a R B s ha hR8 hBfar hs
  have hinit := actual_state_initial_rows ell a R B s
  have hseedq : ‖q 0/E-1‖ ≤ C0/R := by rw [hinit.1]; exact hse.1
  have hseedp : ‖p 0/E-1‖ ≤ C0/R := by rw [hinit.2]; exact hse.2
  have hv := reciprocal_mode_error hEn hw hq hp ha.le hM.le hD.le
    (by positivity : 0 ≤ C0/R) hk hT hTB hqM hE hseedq hseedp
  have hsmall := inverse_radius_small hb hRp hRb
  have hBδ : Real.pi+δ ≤ B := by linarith only [hT]
  have hmass0 := hmass (1/R) (δ) B s (one_div_pos.mpr hRp) hsmall hδ hBδ
  have hn : R/2 ≤ ‖s‖ := by
    have hh := (ExteriorCollar.collar_disk_frequency_control ha hR8 hs).2.2.2.2
    rw [mul_one_div] at hh
    have he := (le_div_iff₀ hRp).mp hh
    linarith
  have hmassR : (∫ t in (0:ℝ)..(B-Real.pi-δ), ‖w t‖) ≤ (2*K/δ)/R := by
    apply hmass0.trans
    have hprod : (R/2)*δ ≤ ‖s‖*δ := mul_le_mul_of_nonneg_right hn hδ.le
    apply (div_le_div_of_nonneg_left hK.le (mul_pos (by positivity) hδ) hprod).trans_eq
    field_simp
    ring
  have hcost : C0/R+J*(∫ t in (0:ℝ)..(B-Real.pi-δ), ‖w t‖) ≤
      (C0+J*(2*K/δ))/R :=
    (add_le_add_left (mul_le_mul_of_nonneg_left hmassR hJ.le) _).trans_eq (by ring)
  have hbnd : (1+Real.exp (2*a*B))*(C0/R+J*(∫ t in (0:ℝ)..(B-Real.pi-δ), ‖w t‖)) ≤ C/R :=
    (mul_le_mul_of_nonneg_left hcost (by positivity)).trans_eq (by dsimp [C]; ring)
  exact ⟨hv.1.trans hbnd,hv.2.trans hbnd⟩

end RWZ.QNMFirstCorrection
