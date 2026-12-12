import RWZ.QuadrantMaximumBoundary

namespace RWZ
open Real Complex Set Filter Metric Bornology
open scoped Topology

theorem quadrant_phase_comparison {f : ℂ → ℂ} {a r C M : ℝ} {c k : ℂ}
    (har : a≤r) (hr : 0<r) (hC : 0≤C) (hM : 0≤M) (hc : ‖c‖≤1)
    (hf : ∀ R : ℝ, DiffContOnCl ℂ f (fourthQuadrantAnnulus r R))
    (hbound : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ → ‖f z‖≤M)
    (haxis : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ →
      (z.re=0 ∨ z.im=0) → ‖f z‖≤C/Real.sqrt ‖z‖)
    (hkre : 0<k.re) (hkim : k.im<0) (hkr : r<‖k‖) :
    (c*f k).re≤C/Real.sqrt r+M*r*((1-Complex.I)/k).re := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let L := k.re-k.im
  have hL : 0≤L := by dsimp [L];linarith only [hkre,hkim]
  let η := ε/(L+1)
  have hη : 0<η := div_pos hε (by linarith only [hL])
  let R := max (‖k‖+1) (M/η+1)
  have hkR : ‖k‖<R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have houter : M≤η*R := by
    have hh : M/η≤R := le_trans (by linarith) (le_max_right _ _)
    exact (div_le_iff₀ hη).mp hh |>.trans_eq (by ring)
  have hobs : k∈fourthQuadrantAnnulus r R := ⟨hkre,hkim,hkr,hkR⟩
  have hh := quadrant_penalty_annulus_compare (hf R) har hr hC hM hη.le hc houter
    hbound haxis (subset_closure hobs)
  have hpenalty : η*(k.re-k.im)≤ε := by
    change (ε/(L+1))*L≤ε
    calc
      _≤(ε/(L+1))*(L+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _=ε := by field_simp
  linarith only [hh,hpenalty]

/-- Quantified quadrant error from actual-compatible annular regularity,
global boundedness and BOTH axis errors. This is a generic analytic
instrument until those inputs are supplied by the physical backend. -/
theorem quadrant_axis_decay_comparison {f : ℂ → ℂ} {a r C M : ℝ} {k : ℂ}
    (har : a≤r) (hr : 0<r) (hC : 0≤C) (hM : 0≤M)
    (hf : ∀ R : ℝ, DiffContOnCl ℂ f (fourthQuadrantAnnulus r R))
    (hbound : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ → ‖f z‖≤M)
    (haxis : ∀ z : ℂ, 0≤z.re → z.im≤0 → a≤‖z‖ →
      (z.re=0 ∨ z.im=0) → ‖f z‖≤C/Real.sqrt ‖z‖)
    (hkre : 0≤k.re) (hkim : k.im≤0) (hkr : r<‖k‖) :
    ‖f k‖≤C/Real.sqrt r+Real.sqrt 2*M*r/‖k‖ := by
  have hkn : 0<‖k‖ := hr.trans hkr
  have hka : a≤‖k‖ := har.trans hkr.le
  have htail : 0≤Real.sqrt 2*M*r/‖k‖ := by positivity
  have hax (h : k.re=0 ∨ k.im=0) :
      ‖f k‖≤C/Real.sqrt r+Real.sqrt 2*M*r/‖k‖ := by
    have hh := haxis k hkre hkim hka h
    have hsmall : C/Real.sqrt ‖k‖≤C/Real.sqrt r :=
      div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt hkr.le)
    linarith only [hh,hsmall,htail]
  by_cases hre : k.re=0
  · exact hax (Or.inl hre)
  by_cases him : k.im=0
  · exact hax (Or.inr him)
  apply norm_le_of_constant_phases
  intro c hc
  have hh := quadrant_phase_comparison har hr hC hM hc hf hbound haxis
    (lt_of_le_of_ne hkre (Ne.symm hre)) (lt_of_le_of_ne hkim him) hkr
  have hb := (fourth_quadrant_reciprocal_bounds hkre hkim (norm_pos_iff.mp hkn)).2
  calc
    _≤C/Real.sqrt r+M*r*((1-Complex.I)/k).re := hh
    _≤C/Real.sqrt r+M*r*(Real.sqrt 2/‖k‖) := by gcongr
    _=_ := by ring

end RWZ
