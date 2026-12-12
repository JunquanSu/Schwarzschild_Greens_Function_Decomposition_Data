import RWZ.ComplexHorizonFamily

namespace RWZ
open MeasureTheory Filter
open scoped Topology

theorem complex_horizon_homogeneous_zero {z : ℂ} {A : ℝ} {V : ℝ → ℝ} {d : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hA : 0 ≤ A) (hV : Integrable V)
    (hd : Continuous d) (hs : potentialMass V < ‖z‖) (hb : ∀ X, ‖d X‖ ≤ A)
    (heq : ∀ X, d X = ∫ u, complexHorizonKernel z X u*(V u:ℂ)*d u) : ∀ X, d X = 0 := by
  let r := potentialMass V/‖z‖
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr0 : 0 ≤ r := div_nonneg (integral_nonneg (fun u => abs_nonneg _)) hn.le
  have hr1 : r < 1 := (div_lt_one hn).mpr hs
  have hiter : ∀ n : ℕ, ∀ X, ‖d X‖ ≤ A*r^n := by
    intro n
    induction n with
    | zero => intro X; simpa using hb X
    | succ n ih =>
      intro X
      rw [heq X]
      apply ((complex_horizon_operator_control hz hz0 (show 0 ≤ A*r^n by positivity) hV hd ih).1 X).2.trans_eq
      rw [pow_succ]
      dsimp [r]
      ring
  have hl : Tendsto (fun n : ℕ => -(A*r^n)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul A).neg
  intro X
  have hh : 0 ≤ -‖d X‖ := le_of_tendsto' hl (fun n => by linarith [hiter n X])
  exact norm_eq_zero.mp (by linarith [norm_nonneg (d X)])

theorem complex_horizon_volterra_unique {z : ℂ} {A : ℝ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hA : 0 ≤ A) (hV : Integrable V)
    (hs : potentialMass V < ‖z‖) (hf : Continuous f) (hb : ∀ X, ‖f X‖ ≤ A)
    (heq : ∀ X, f X = 1+∫ u, complexHorizonKernel z X u*(V u:ℂ)*f u) :
    f = complexHorizonEnvelope V z := by
  let B := (1-potentialMass V/‖z‖)⁻¹
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hB : 0 ≤ B := inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt ((div_lt_one hn).mpr hs)))
  have hc := complex_horizon_envelope_control hz hz0 hV hs
  have hdiff (X : ℝ) : ‖f X-complexHorizonEnvelope V z X‖ ≤ A+B :=
    (norm_sub_le _ _).trans (add_le_add (hb X) (hc.2 X))
  have hzero := complex_horizon_homogeneous_zero hz hz0 (add_nonneg hA hB) hV (hf.sub hc.1) hs hdiff
    (fun X => by
      have hi := ((complex_horizon_operator_control hz hz0 hA hV hf hb).1 X).1
      have hj := ((complex_horizon_operator_control hz hz0 hB hV hc.1 hc.2).1 X).1
      have hm : (fun u => complexHorizonKernel z X u*(V u:ℂ)*(f u-complexHorizonEnvelope V z u)) =
          (fun u => complexHorizonKernel z X u*(V u:ℂ)*f u-complexHorizonKernel z X u*(V u:ℂ)*complexHorizonEnvelope V z u) := by
        funext u
        ring
      rw [hm,integral_sub hi hj,heq X,complex_horizon_envelope_equation hz hz0 hV hs X]
      ring)
  funext X
  exact sub_eq_zero.mp (hzero X)
end RWZ
