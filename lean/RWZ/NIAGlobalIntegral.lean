import RWZ.NIAGlobalLocal
import RWZ.LowFrequencyAmplitudeOriginIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RWZ.NIAGlobal
open Set Filter Complex ExteriorJost MeasureTheory GreenKernel
open scoped Topology

/-- Exact phase and inverse-transform normalization, at every real rate.
There is no fit, shift, or discarded pointwise factor. -/
theorem raw_density_origin_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y v : ℝ) :
    NIAHighFrequency.rawTimeDensity p ell hell v X Y T=
      lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y v/(2*(Real.pi:ℂ)*I) := by
  unfold NIAHighFrequency.rawTimeDensity niaGreenJump lowFrequencyAmplitudeOriginIntegrand
  rw [show -(v:ℂ)*(T:ℂ)=((-v*T:ℝ):ℂ) by push_cast; ring,Complex.ofReal_exp]
  ring

theorem actual_raw_IR_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ε : ℝ,0<ε ∧ IntegrableOn (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) (Ioc 0 ε) := by
  obtain ⟨ε,C,hε,_,_,_,_,hi,_⟩ := low_frequency_amplitude_actual_origin_IR p ell hell T X Y
  refine ⟨ε,hε,?_⟩
  simpa only [←raw_density_origin_dictionary] using hi.div_const (2*(Real.pi:ℂ)*I)

/-- Full positive NIA ordinary cut is absolutely integrable for strict
late time, combining actual IR, every middle frequency, and actual UV.
The common polar AS contour residue remains a separate spectral term. -/
theorem actual_full_NIA_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : NIAHighFrequency.spatialBudget X Y<T) :
    IntegrableOn (NIAHighFrequency.rawTimeDensity p ell hell · X Y T) (Ioi 0) := by
  obtain ⟨ε,hε,hi⟩ := actual_raw_IR_integrable p ell hell T X Y
  obtain ⟨a,ha,hu⟩ := NIAHighFrequency.raw_strict_integral p ell hell hX hY hT
  have hm := (actual_raw_locally_integrable p ell hell T X Y).integrableOn_compact_subset
    (show Icc ε a⊆Ioi 0 from fun _ hx=>hε.trans_le hx.1) isCompact_Icc
  apply ((hi.union hm).union hu).mono_set
  intro v hv
  by_cases hve : v≤ε
  · exact Or.inl (Or.inl ⟨hv,hve⟩)
  · by_cases hva : v≤a
    · exact Or.inl (Or.inr ⟨(not_le.mp hve).le,hva⟩)
    · exact Or.inr (not_le.mp hva)

/-- Ordinary upper cutoff now ranges from zero, not merely a large
unknown UV threshold. The underlying integral is Bochner L1. -/
theorem actual_full_NIA_upper_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : NIAHighFrequency.spatialBudget X Y<T) :
    Tendsto (fun R : ℝ=>∫v in (0:ℝ)..R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)
      atTop (𝓝 (∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (actual_full_NIA_integrable p ell hell hX hY hT) tendsto_id

end RWZ.NIAGlobal
