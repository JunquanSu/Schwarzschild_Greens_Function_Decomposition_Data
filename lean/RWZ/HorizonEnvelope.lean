import RWZ.HorizonVolterra

namespace RWZ
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def horizonEnvelope (V : ℝ → ℝ) (ν X : ℝ) : ℝ := ∑' n, horizonTerm V ν n X

/-- The actual positive-frequency horizon construction is continuous and
lies between one and its convergent geometric majorant. -/
theorem horizon_envelope_control {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) :
    Continuous (horizonEnvelope V ν) ∧
    ∀ X, 1 ≤ horizonEnvelope V ν X ∧ horizonEnvelope V ν X ≤ (1-potentialMass V/ν)⁻¹ := by
  let r := potentialMass V/ν
  have hr0 : 0 ≤ r := div_nonneg (integral_nonneg (fun u => abs_nonneg _)) hν.le
  have hr1 : r < 1 := (div_lt_one hν).mpr hsmall
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have hbound (n : ℕ) (X : ℝ) : ‖horizonTerm V ν n X‖ ≤ r^n := by
    rw [Real.norm_of_nonneg ((horizon_term_control hν hV hpos n).2 X).1]
    exact (horizon_term_control hν hV hpos n).2 X |>.2
  constructor
  · exact continuous_tsum (fun n => (horizon_term_control hν hV hpos n).1) hg.summable hbound
  · intro X
    have hs : Summable (fun n => horizonTerm V ν n X) := Summable.of_norm_bounded _ hg.summable (fun n => hbound n X)
    constructor
    · unfold horizonEnvelope
      rw [hs.tsum_eq_zero_add]
      have ht : 0 ≤ ∑' n, horizonTerm V ν (n+1) X := tsum_nonneg (fun n => (horizon_term_control hν hV hpos (n+1)).2 X |>.1)
      simp only [horizonTerm] at *
      linarith
    · apply le_trans (le_abs_self (horizonEnvelope V ν X))
      exact tsum_of_norm_bounded hg (fun n => hbound n X)

/-- Uniform 1+O(1/nu) actual horizon-envelope error. No envelope estimate
is an input; nu>=2Q is an explicit sufficient high-frequency threshold. -/
theorem horizon_envelope_error {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hlarge : 2*potentialMass V ≤ ν) (X : ℝ) :
    |horizonEnvelope V ν X-1| ≤ 2*potentialMass V/ν := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  have hsmall : potentialMass V < ν := by linarith
  have hb := (horizon_envelope_control hν hV hpos hsmall).2 X
  let r := potentialMass V/ν
  have hr0 : 0 ≤ r := div_nonneg hQ hν.le
  have hrhalf : r ≤ 1/2 := (div_le_iff₀ hν).mpr (by linarith)
  have hr1 : 0 < 1-r := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]
  calc
    _ ≤ (1-r)⁻¹-1 := sub_le_sub_right hb.2 1
    _ = r/(1-r) := by field_simp
    _ ≤ 2*r := by
      apply (div_le_iff₀ hr1).mpr
      have h := mul_nonneg hr0 (show 0 ≤ 1-2*r by linarith)
      nlinarith
    _ = _ := by dsimp [r]; ring
end RWZ
