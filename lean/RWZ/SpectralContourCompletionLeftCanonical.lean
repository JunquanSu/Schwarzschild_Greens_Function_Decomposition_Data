import RWZ.SpectralContourCompletionBromwich
import RWZ.HorizonSplitResidueMeromorphic
import RWZ.HorizonDiskBoundsAnalytic
import RWZ.SpecialFrequencyFullKernelAnalytic

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

/-- Genuine canonical parameter analyticity on EVERY nonresonant point.
The frozen strip, strict-bank and sine-clear proofs cover complementary
regions; a nonreal point on a real sine-clearance line is not discarded. -/
theorem left_canonical_nonresonant_analytic (d : PhysicalHorizonExpansion) (X : ℝ)
    (s0 : ℂ) (hn : HorizonNonresonant s0) :
    AnalyticAt ℂ (fun s=>canonicalHorizon d s X) s0 := by
  by_cases hi : s0.im<0
  · have hd : s0∈rayDampingDomain 1 := by
      simpa [rayDampingDomain,damping,speed,Complex.mul_re] using neg_pos.mpr hi
    exact (full_kernel_canonical_rows_analytic d X 1 hd).1
  by_cases hp : 0<s0.im
  · have hd : s0∈rayDampingDomain (-1) := by
      simpa [rayDampingDomain,damping,speed,Complex.mul_re] using hp
    exact (full_kernel_canonical_rows_analytic d X (-1) hd).1
  have him : s0.im=0 := by linarith
  by_cases hr : -(1/4:ℝ)<s0.re
  · exact GreenKernel.ClosedContinuation.canonical_strip_analytic d X s0 hr
  by_cases hsine : Real.sin (2*Real.pi*s0.re)=0
  · have hν : 0< -s0.re := by linarith
    have hclear : Real.sin (2*Real.pi*(-(-s0.re)))=0 := by simpa only [neg_neg] using hsine
    obtain ⟨N,hN,hNs⟩ := FrequencyContourMeromorphic.negative_sine_lattice hν hclear
    have hs0 : s0= -((-s0.re:ℝ):ℂ) := by
      apply Complex.ext <;> simp [him]
    have he : (N:ℂ)+2*s0=0 := by rw [hs0,hNs];ring
    exact (hn N hN he).elim
  · exact (horizon_disk_bounds_canonical_rows_analytic d X s0 hsine).1

/-- The actual globally propagated canonical family has only its known
negative half-integer meromorphic germs; assigned centers are not called
analytic finite limits. -/
theorem left_canonical_meromorphic (d : PhysicalHorizonExpansion) (X : ℝ) (s0 : ℂ) :
    MeromorphicAt (fun s=>canonicalHorizon d s X) s0 := by
  classical
  by_cases hn : HorizonNonresonant s0
  · exact (left_canonical_nonresonant_analytic d X s0 hn).meromorphicAt
  · unfold HorizonNonresonant at hn
    push_neg at hn
    obtain ⟨N,hN,he⟩ := hn
    have hs : s0= -(N:ℂ)/2 := by linear_combination (1/2:ℂ)*he
    rw [hs]
    exact canonical_horizon_meromorphic d N hN X

end RWZ.SpectralContourCompletion
