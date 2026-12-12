import RWZ.SpectralContourCompletionFreeLimit

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem free_time_physical_dictionary (k : ℂ) (T X Y : ℝ) :
    Complex.exp (-I*k*(T:ℂ))*freeKernel k X Y=
      freeTimeScalar (T-|X-Y|) k := by
  unfold freeKernel freeTimeScalar
  rw [←mul_div_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

/-- SAME source-normalized free Green function on the actual positive
Bromwich line, as an ordinary finite-cutoff limit. No equality-front case. -/
theorem actual_free_bromwich_limit (c : ℝ) (hc : 0<c) (T X Y : ℝ)
    (hT : |X-Y|<T) :
    (∀ R : ℝ,IntervalIntegrable (fun ξ : ℝ =>
      Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))*
        freeKernel ((ξ:ℂ)+(c:ℂ)*I) X Y) volume (-R) R) ∧
    Tendsto (fun R : ℝ => (1/(2*Real.pi:ℂ))*
      ∫ ξ in -R..R,Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))*
        freeKernel ((ξ:ℂ)+(c:ℂ)*I) X Y) atTop (𝓝 (-1/2:ℂ)) := by
  have h := free_time_scalar_inverse_limit (sub_pos.mpr hT) hc
  simpa only [free_time_physical_dictionary,point,one_mul] using h

end RWZ.SpectralContourCompletion
