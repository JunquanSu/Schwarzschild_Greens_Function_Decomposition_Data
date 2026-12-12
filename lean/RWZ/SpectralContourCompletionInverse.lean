import RWZ.SpectralContourCompletionFreePhysical
import RWZ.RetardedInverseTimeCausality

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem actual_free_subtracted_line_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y ξ : ℝ) :
    bromwichIntegrand p ell hell c hc T X Y ξ=
      Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))*freeKernel ((ξ:ℂ)+(c:ℂ)*I) X Y+
        Complex.exp ((c*T:ℝ):ℂ)*RetardedInverse.modulatedRemainder p ell hell c hc X Y T ξ := by
  have hk : I*RetardedInverse.lineS c ξ=(ξ:ℂ)+(c:ℂ)*I := by
    unfold RetardedInverse.lineS
    ring_nf
    simp
  have he : Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))=
      Complex.exp ((c*T:ℝ):ℂ)*Complex.exp (-I*(ξ:ℂ)*(T:ℂ)) := by
    rw [bromwich_frequency]
    have he' : RetardedInverse.lineS c ξ*(T:ℂ)=(c*T:ℝ)+(-I*(ξ:ℂ)*(T:ℂ)) := by
      unfold RetardedInverse.lineS
      push_cast
      ring
    rw [he',Complex.exp_add]
  rw [actual_bromwich_phase,he]
  unfold RetardedInverse.modulatedRemainder RetardedInverse.lineRemainder
  rw [hk]
  ring

theorem actual_finite_inverse_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y R : ℝ) :
    finiteBromwich p ell hell c hc R T X Y=
      (1/(2*Real.pi:ℂ))*(∫ ξ in -R..R,
        Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))*freeKernel ((ξ:ℂ)+(c:ℂ)*I) X Y)+
      (Complex.exp ((c*T:ℝ):ℂ)/(2*Real.pi:ℂ))*
        (∫ ξ in -R..R,RetardedInverse.modulatedRemainder p ell hell c hc X Y T ξ) := by
  have hfree : IntervalIntegrable (fun ξ : ℝ =>
      Complex.exp (-I*((ξ:ℂ)+(c:ℂ)*I)*(T:ℂ))*freeKernel ((ξ:ℂ)+(c:ℂ)*I) X Y) volume (-R) R := by
    simpa only [free_time_physical_dictionary,point,one_mul] using
      (free_time_horizontal_continuous (T-|X-Y|) hc.ne').intervalIntegrable (-R) R
  have hmod : IntervalIntegrable (RetardedInverse.modulatedRemainder p ell hell c hc X Y T) volume (-R) R :=
    (RetardedInverse.actual_modulated_remainder_integrable p ell hell c hc X Y T).intervalIntegrable
  unfold finiteBromwich
  simp_rw [actual_free_subtracted_line_dictionary p ell hell c hc T X Y]
  rw [intervalIntegral.integral_add hfree (hmod.const_mul _),intervalIntegral.integral_const_mul]
  ring

/-- Actual finite-cutoff inverse of the SAME canonical full Green
function equals the already constructed retarded time kernel in the strict
post-front domain. Free and remainder contributions have different
convergence mechanisms; no whole free Bochner integral is asserted. -/
theorem actual_bromwich_inverse_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hT : |X-Y|<T) :
    Tendsto (fun R : ℝ => finiteBromwich p ell hell c hc R T X Y) atTop
      (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) := by
  have hfree := (actual_free_bromwich_limit c hc T X Y hT).2
  have hmod := intervalIntegral_tendsto_integral
    (RetardedInverse.actual_modulated_remainder_integrable p ell hell c hc X Y T)
    (show Tendsto (fun R : ℝ => -R) atTop atBot from tendsto_neg_atTop_atBot) tendsto_id
  have hsum := hfree.add (hmod.const_mul (Complex.exp ((c*T:ℝ):ℂ)/(2*Real.pi:ℂ)))
  rw [RetardedInverseTime.timeKernel_line p ell hell c hc X Y T,if_pos hT]
  exact hsum.congr' (Eventually.of_forall (fun R : ℝ => (actual_finite_inverse_dictionary p ell hell c hc T X Y R).symm))

end RWZ.SpectralContourCompletion
