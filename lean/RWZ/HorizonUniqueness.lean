import RWZ.HorizonEquation

namespace RWZ
open Real MeasureTheory Filter
open scoped Topology

/-- Uniqueness of the actual horizon integral construction in its bounded
continuous class, proved by iterated contraction rather than assumed. -/
theorem horizon_homogeneous_zero {ν A : ℝ} {V d : ℝ → ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hV : Integrable V) (hd : Continuous d)
    (hsmall : potentialMass V < ν) (hb : ∀ X, |d X| ≤ A)
    (heq : ∀ X, d X = ∫ u, horizonKernel ν X u*V u*d u) : ∀ X, d X = 0 := by
  let r := potentialMass V/ν
  have hr0 : 0 ≤ r := div_nonneg (integral_nonneg (fun u => abs_nonneg _)) hν.le
  have hr1 : r < 1 := (div_lt_one hν).mpr hsmall
  have hiter : ∀ n : ℕ, ∀ X, |d X| ≤ A*r^n := by
    intro n
    induction n with
    | zero => intro X; simpa using hb X
    | succ n ih =>
        intro X
        have hctrl := horizon_operator_control hν (show 0 ≤ A*r^n by positivity) hV hd ih
        rw [heq X]
        apply (hctrl.1 X).2.trans_eq
        rw [pow_succ]
        dsimp [r]
        ring
  have hl : Tendsto (fun n : ℕ => -(A*r^n)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul A).neg
  intro X
  have hz : 0 ≤ -|d X| := le_of_tendsto' hl (fun n => by linarith [hiter n X])
  have ha : |d X| = 0 := by linarith [abs_nonneg (d X)]
  exact abs_eq_zero.mp ha

/-- Identification with any bounded continuous solution of the manuscript's
positive-frequency Volterra equation. The integral equation is the defining
source problem, while convergence, uniqueness and its error estimates are
proved conclusions. This does not identify a complex-frequency continuation. -/
theorem horizon_volterra_unique {ν A : ℝ} {V f : ℝ → ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (hf : Continuous f) (hb : ∀ X, |f X| ≤ A)
    (heq : ∀ X, f X = 1+∫ u, horizonKernel ν X u*V u*f u) :
    f = horizonEnvelope V ν := by
  let B := (1-potentialMass V/ν)⁻¹
  have hB : 0 ≤ B := by
    have hh : potentialMass V/ν < 1 := (div_lt_one hν).mpr hsmall
    exact inv_nonneg.mpr (by linarith)
  have hc := horizon_envelope_control hν hV hpos hsmall
  have hF (u : ℝ) : |horizonEnvelope V ν u| ≤ B := by
    rw [abs_of_nonneg (by linarith [(hc.2 u).1])]
    exact (hc.2 u).2
  have hdiff (X : ℝ) : |f X-horizonEnvelope V ν X| ≤ A+B :=
    (abs_sub (f X) (horizonEnvelope V ν X)).trans (add_le_add (hb X) (hF X))
  have hzero := horizon_homogeneous_zero hν (add_nonneg hA hB) hV (hf.sub hc.1) hsmall hdiff
    (fun X => by
      have hi := ((horizon_operator_control hν hA hV hf hb).1 X).1
      have hj := ((horizon_operator_control hν hB hV hc.1 hF).1 X).1
      have hm : (fun u => horizonKernel ν X u*V u*(f u-horizonEnvelope V ν u)) =
          (fun u => horizonKernel ν X u*V u*f u-horizonKernel ν X u*V u*horizonEnvelope V ν u) := by
        funext u
        ring
      rw [hm,integral_sub hi hj,heq X,horizon_envelope_equation hν hV hpos hsmall X]
      ring)
  funext X
  exact sub_eq_zero.mp (hzero X)
end RWZ
