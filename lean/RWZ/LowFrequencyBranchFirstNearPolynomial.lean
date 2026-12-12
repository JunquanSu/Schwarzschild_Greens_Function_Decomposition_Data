import RWZ.LowFrequencyBranchFirstFarApprox

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Automatic local bounds for the ACTUAL finite reference and residual
polynomials, before any frequency-dependent ray estimate. -/
theorem actual_polynomial_near_bounds (ell : ℕ) :
    ∃ δ m M : ℝ, 0 < δ ∧ 0 < m ∧ 0 < M ∧ ∀ z : ℂ, ‖z‖ ≤ δ →
      m ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ ∧
      ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ ≤ M ∧
      ‖((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval z‖ ≤ M := by
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  let Q := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  have hn : P.eval 0 ≠ 0 := by
    rw [low_frequency_amplitude_complex_zero]
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have hp : 0 < ‖P.eval 0‖ := norm_pos_iff.mpr hn
  have hP : ContinuousAt (fun z : ℂ => ‖P.eval z‖) 0 := P.continuous.norm.continuousAt
  have hQ : ContinuousAt (fun z : ℂ => ‖Q.eval z‖) 0 := Q.continuous.norm.continuousAt
  have hPn : {z : ℂ | ‖P.eval 0‖/2 < ‖P.eval z‖ ∧ ‖P.eval z‖ < ‖P.eval 0‖+1} ∈ 𝓝 0 :=
    hP.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hQn : {z : ℂ | ‖Q.eval z‖ < ‖Q.eval 0‖+1} ∈ 𝓝 0 :=
    hQ.preimage_mem_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hPn hQn)
  refine ⟨ε/2,‖P.eval 0‖/2,max (‖P.eval 0‖+1) (‖Q.eval 0‖+1),by positivity,by positivity,
    lt_of_lt_of_le (by positivity : 0 < ‖P.eval 0‖+1) (le_max_left _ _),?_⟩
  intro z hz
  have hz' : z ∈ Metric.ball (0:ℂ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have hb := hball hz'
  exact ⟨hb.1.1.le,hb.1.2.le.trans (le_max_left _ _),hb.2.le.trans (le_max_right _ _)⟩

end RWZ.LowFrequencyBranchFirst.Near
