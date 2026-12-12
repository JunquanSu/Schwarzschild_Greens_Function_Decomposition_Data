import RWZ.QuadrantMaximumFunction

namespace RWZ
open Real Complex Set Filter Metric Bornology
open scoped Topology

theorem quadrant_penalty_frontier {f : ℂ → ℂ} {a r R C M η : ℝ} {c : ℂ}
    (har : a≤r) (hr : 0<r) (hC : 0≤C) (hM : 0≤M) (hη : 0≤η) (hc : ‖c‖≤1)
    (houter : M≤η*R)
    (hbound : ∀ k : ℂ, 0≤k.re → k.im≤0 → a≤‖k‖ → ‖f k‖≤M)
    (haxis : ∀ k : ℂ, 0≤k.re → k.im≤0 → a≤‖k‖ →
      (k.re=0 ∨ k.im=0) → ‖f k‖≤C/Real.sqrt ‖k‖) :
    ∀ k∈frontier (fourthQuadrantAnnulus r R),
      (quadrantPenalizedError f c (C/Real.sqrt r) M r η k).re≤0 := by
  intro k hk
  obtain ⟨hclosed,hedge⟩ := fourth_quadrant_annulus_frontier r R hk
  have hkre : 0≤k.re := hclosed.1
  have hkim : k.im≤0 := hclosed.2.1
  have hkr : r≤‖k‖ := hclosed.2.2.1
  have hka : a≤‖k‖ := har.trans hkr
  have hkn : 0<‖k‖ := hr.trans_le hkr
  have hk0 : k≠0 := norm_pos_iff.mp hkn
  have hrec := fourth_quadrant_reciprocal_bounds hkre hkim hk0
  have hlin := fourth_quadrant_linear_bounds hkre hkim
  have hrec0 : 0≤((1-Complex.I)/k).re := (one_div_pos.mpr hkn).le.trans hrec.1
  have hlin0 : 0≤k.re-k.im := (norm_nonneg k).trans hlin.1
  have hA : 0≤C/Real.sqrt r := div_nonneg hC (Real.sqrt_nonneg r)
  have hMR : 0≤M*r*((1-Complex.I)/k).re := mul_nonneg (mul_nonneg hM hr.le) hrec0
  have hηL : 0≤η*(k.re-k.im) := mul_nonneg hη hlin0
  have hphase : (c*f k).re≤M := (phase_real_le_norm hc).trans (hbound k hkre hkim hka)
  rw [quadrant_penalty_real]
  have hax (h : k.re=0 ∨ k.im=0) :
      (c*f k).re-C/Real.sqrt r-M*r*((1-Complex.I)/k).re-η*(k.re-k.im)≤0 := by
    have hf := (phase_real_le_norm hc).trans (haxis k hkre hkim hka h)
    have hsmall : C/Real.sqrt ‖k‖≤C/Real.sqrt r :=
      div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt hkr)
    linarith only [hf,hsmall,hMR,hηL]
  rcases hedge with hre|him|hin|hout
  · exact hax (Or.inl hre)
  · exact hax (Or.inr him)
  · have hh : 1≤r*((1-Complex.I)/k).re := by
      have h := hrec.1
      rw [hin] at h
      exact (div_le_iff₀ hr).mp h |>.trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_left hh hM
    nlinarith only [hphase,hm,hA,hηL]
  · have hh : M≤η*(k.re-k.im) := by
      have h := mul_le_mul_of_nonneg_left hlin.1 hη
      rw [hout] at h
      exact houter.trans h
    linarith only [hphase,hh,hA,hMR]

theorem quadrant_penalty_annulus_compare {f : ℂ → ℂ} {a r R C M η : ℝ} {c k : ℂ}
    (hf : DiffContOnCl ℂ f (fourthQuadrantAnnulus r R))
    (har : a≤r) (hr : 0<r) (hC : 0≤C) (hM : 0≤M) (hη : 0≤η) (hc : ‖c‖≤1)
    (houter : M≤η*R)
    (hbound : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ → ‖f z‖≤M)
    (haxis : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ →
      (z.re=0 ∨ z.im=0) → ‖f z‖≤C/Real.sqrt ‖z‖)
    (hk : k∈closure (fourthQuadrantAnnulus r R)) :
    (c*f k).re≤C/Real.sqrt r+M*r*((1-Complex.I)/k).re+η*(k.re-k.im) := by
  have hh := real_part_le_of_frontier (fourth_quadrant_annulus_bounded r R)
    (quadrant_penalty_diffCont_of_annulus hf hr c (C/Real.sqrt r) M η)
    (quadrant_penalty_frontier har hr hC hM hη hc houter hbound haxis) hk
  rw [quadrant_penalty_real] at hh
  linarith only [hh]

end RWZ
