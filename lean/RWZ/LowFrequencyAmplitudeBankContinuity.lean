import RWZ.LowFrequencyAmplitudeBankOrdered
import RWZ.LowFrequencyBranchFirstFiniteJet

namespace RWZ
open Set Filter Complex Polynomial ExteriorJost
open scoped Topology

/-- Only FINITE true-kernel frequency continuity is consumed from the
frozen finite-jet packet. No infinite first-difference interchange occurs. -/
theorem low_frequency_amplitude_bank_kernel_frequency_continuous (ell : ℕ) (A σ t u : ℝ) (hA : 0<A) :
    ContinuousAt (fun s : ℂ => lowFrequencyAmplitudeAngularKernel ell s A σ t u) 0 := by
  by_cases hut : u≤t
  · simp_rw [low_frequency_amplitude_angular_kernel_zero ell _ A σ hut]
    exact continuousAt_const
  · have htu : t≤u := le_of_not_ge hut
    have h := (LowFrequencyBranchFirst.Frequency.actual_finite_kernel_derivative ell
      (A:=A) (σ:=σ) hA t u htu).continuousAt
    simpa only [LowFrequencyBranchFirst.Frequency.finiteKernel,lowFrequencyAmplitudeAngularKernel,
      max_eq_right htu] using h

theorem low_frequency_amplitude_bank_residual_frequency_continuous (ell : ℕ) (Z : ℂ) :
    ContinuousAt (fun s : ℂ => lowFrequencyAmplitudeSheetPerturbation ell s Z) 0 := by
  let r := exteriorAnalyticRho Z
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  let Q := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  have hp : Continuous (fun s : ℂ => P.eval (s*r)) := (Polynomial.continuous P).comp (continuous_id.mul continuous_const)
  have hq : Continuous (fun s : ℂ => Q.eval (s*r)) := (Polynomial.continuous Q).comp (continuous_id.mul continuous_const)
  have hn : P.eval ((0:ℂ)*r) ≠ 0 := by
    simp only [zero_mul,P,low_frequency_amplitude_complex_zero]
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  exact continuousAt_const.mul (hq.continuousAt.div hp.continuousAt hn)

theorem low_frequency_amplitude_bank_interaction_frequency_continuous (ell : ℕ) (A σ X u : ℝ) (hA : 0<A) :
    ContinuousAt (fun s : ℂ => lowFrequencyAmplitudeAngularInteraction ell s A σ X u) 0 := by
  have hk := low_frequency_amplitude_bank_kernel_frequency_continuous ell A σ (max (-X) 0) (-u) hA
  have hr := low_frequency_amplitude_bank_residual_frequency_continuous ell (exteriorRayPoint A 0 σ (-u))
  exact ((continuousAt_const.mul hk).neg).mul hr

end RWZ
