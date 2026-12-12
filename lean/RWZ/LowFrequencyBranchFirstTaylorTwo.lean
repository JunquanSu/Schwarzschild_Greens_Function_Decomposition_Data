import RWZ.LowFrequencyBranchFirstNearHolomorphic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral Complex
open scoped Topology NNReal ENNReal Interval

/-- Quantitative Taylor instrument for the actual shrinking near disk.
The Cauchy circle is r/2, strictly INSIDE the open holomorphy disk. Thus
no continuity on the original boundary is inferred from open holomorphy.
The following actual consumer supplies all its bounds and holomorphy. -/
theorem complex_taylor_two_bound {f : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hb : ∀ w : ℂ, ‖w‖ ≤ r → ‖f w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r/4) :
    ‖f z-f 0-z*deriv f 0‖ ≤ (8*M/r^2)*‖z‖^2 := by
  let R : ℝ≥0 := ⟨r/2,by positivity⟩
  have hR : 0 < R := by change 0 < r/2;positivity
  have hRd : DifferentiableOn ℂ f (Metric.closedBall 0 (R:ℝ)) := by
    apply hd.mono
    intro w hw
    rw [Metric.mem_ball,dist_zero_right]
    have hh : ‖w‖ ≤ r/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    linarith
  let p := cauchyPowerSeries f 0 R
  have hf : HasFPowerSeriesOnBall f p 0 R := hRd.hasFPowerSeriesOnBall hR
  have havg : (2*Real.pi)⁻¹*(∫ θ : ℝ in (0)..2*Real.pi,‖f (circleMap 0 R θ)‖) ≤ M := by
    have hc : ∀ θ ∈ Ι (0:ℝ) (2*Real.pi), ‖‖f (circleMap 0 R θ)‖‖ ≤ M := by
      intro θ _hθ
      rw [norm_norm]
      apply hb
      rw [norm_circleMap_zero,abs_of_nonneg R.coe_nonneg]
      change r/2 ≤ r
      linarith
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hc
    have hj : (∫ θ : ℝ in (0)..2*Real.pi,‖f (circleMap 0 R θ)‖) ≤ M*(2*Real.pi) := by
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos Real.two_pi_pos] using hi)
    have hh := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr Real.two_pi_pos.le)
    exact hh.trans_eq (by field_simp [Real.two_pi_pos.ne'])
  have hp (n : ℕ) : ‖p n‖ ≤ M*(R:ℝ)⁻¹^n := by
    have hh := norm_cauchyPowerSeries_le f 0 R n
    rw [abs_of_nonneg R.coe_nonneg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right havg (by positivity : 0 ≤ (R:ℝ)⁻¹^n))
  let q := ‖z‖/(R:ℝ)
  have hq0 : 0 ≤ q := by dsimp [q];positivity
  have hq : q ≤ 1/2 := by
    apply (div_le_iff₀ (show 0 < (R:ℝ) from hR)).mpr
    change ‖z‖ ≤ 1/2*(r/2)
    linarith
  have hq1 : q < 1 := by linarith
  have hterms (n : ℕ) : ‖p n (fun _ => z)‖ ≤ M*q^n := by
    calc
      _ ≤ ‖p n‖*∏ _i : Fin n,‖z‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖p n‖*‖z‖^n := by simp
      _ ≤ (M*(R:ℝ)⁻¹^n)*‖z‖^n := mul_le_mul_of_nonneg_right (hp n) (by positivity)
      _ = _ := by dsimp [q];rw [div_pow];ring
  have hzball : z ∈ EMetric.ball (0:ℂ) (R:ℝ≥0∞) := by
    rw [Metric.emetric_ball_nnreal,Metric.mem_ball,dist_zero_right]
    change ‖z‖ < r/2
    linarith
  have hsum : HasSum (fun n => p n (fun _ => z)) (f z) := by
    simpa only [zero_add] using hf.hasSum hzball
  have hgeom := norm_sub_le_of_geometric_bound_of_hasSum hq1 hterms hsum 2
  have h1 : p 1 (fun _ => z)=z*deriv f 0 := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,pow_one]
    change z*(p 1 (fun _ => 1))=z*deriv f 0
    rw [hf.hasFPowerSeriesAt.deriv]
  have hpartial : (∑ n ∈ Finset.range 2,p n (fun _ => z))=f 0+z*deriv f 0 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    rw [hf.coeff_zero,h1]
  rw [hpartial] at hgeom
  have hrem : ‖f z-f 0-z*deriv f 0‖=‖(f 0+z*deriv f 0)-f z‖ := by
    rw [norm_sub_rev]
    congr 1
    ring
  rw [hrem]
  calc
    _ ≤ M*q^2/(1-q) := hgeom
    _ ≤ 2*M*q^2 := by
      apply (div_le_iff₀ (sub_pos.mpr hq1)).mpr
      nlinarith [mul_nonneg hM (sq_nonneg q),mul_nonneg (mul_nonneg hM (sq_nonneg q)) (show 0 ≤ 1-2*q by linarith)]
    _ = _ := by dsimp [q,R];field_simp [hr.ne'];ring

end RWZ.LowFrequencyBranchFirst.Near
