import RWZ.SpectralContourCompletionFullLate
import RWZ.LowFrequencyAmplitudeBankArc

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- The difference of the SAME finite full origin chain and a literal
lower circle is retained explicitly until its physical limit is proved.
This is FULL only; it cannot discard isolated mixed split contacts/cuts. -/
theorem actual_full_origin_circle_difference {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (p : Parity) (T X Y : ℝ) (P : ℕ→ContourPlan ell hell c) (η : ℕ→ℝ)
    (Q : ∀n : ℕ,Refinement (P n) (η n))
    (hη : ∀n,η n≤(P n).ε) (heps : Tendsto (fun n=>(P n).ε) atTop (𝓝 0)) :
    Tendsto (fun n=>namedOriginCycle (P n) (Q n).n p T X Y-
      lowFrequencyAmplitudeFullOriginLowerArc p ell hell T X Y (P n).ε) atTop (𝓝 0) := by
  obtain ⟨ρ,C,hρ,hC,hbound⟩ := actual_full_named_origin_bound p ell hell T X Y
  have hOrigin : Tendsto (fun n : ℕ=>namedOriginCycle (P n) (Q n).n p T X Y) atTop (𝓝 0) := by
    have hsmall : ∀ᶠn : ℕ in atTop,(P n).ε+2*(Q n).h<ρ := by
      filter_upwards [heps.eventually (eventually_lt_nhds (show (0:ℝ)<ρ/3 by positivity))] with n hn
      have hh := (Q n).h_lt.trans_le (hη n)
      linarith
    have hmajor : Tendsto (fun n : ℕ=>(2*C)*(P n).ε) atTop (𝓝 0) := by
      simpa only [mul_zero] using heps.const_mul (2*C)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun n=>norm_nonneg _)) _ hmajor
    filter_upwards [hsmall] with n hn
    have hh := (Q n).h_lt.trans_le (hη n)
    exact (hbound (P n) (Q n) hn).trans (by nlinarith)
  have heps' : Tendsto (fun n : ℕ=>(P n).ε) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inf.2 ⟨heps,tendsto_principal.2 (Eventually.of_forall (fun n=>(P n).ε_pos))⟩
  have hCircle := (low_frequency_amplitude_actual_full_origin_arcs p ell hell T X Y).2.2.1.comp heps'
  simpa only [sub_zero] using hOrigin.sub hCircle

end RWZ.SpectralContourCompletion
