import RWZ.NIAHighFrequencyRemainder
import RWZ.PIAEndpointConsumerIntegral

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology ComplexConjugate

theorem dominant_time_model_delayed (p : Parity) (ν X Y T : ℝ) :
    dominantTimeModel p ν X Y T=
      ((delayedTerm p (dominantChannel X Y) (T-spatialBudget X Y) ν:ℝ):ℂ) := by
  unfold dominantTimeModel delayedTerm
  push_cast
  ring_nf

theorem dominant_endpoint_improper (p : Parity) (X Y : ℝ) {a : ℝ} (ha : 0<a) :
    ∃ l : ℂ, Tendsto (fun B => ∫ ν in a..B,
      dominantTimeModel p ν X Y (spatialBudget X Y)) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := delayed_term_improper p (dominantChannel X Y) (d:=0) ha le_rfl
  refine ⟨(l:ℂ),?_⟩
  have ht := (Complex.continuous_ofReal.tendsto l).comp hl
  apply ht.congr'
  filter_upwards [] with B
  simp only [Function.comp_def,dominant_time_model_delayed,sub_self,intervalIntegral.integral_ofReal]

theorem dominant_endpoint_nonabsolute (p : Parity) (X Y : ℝ) {a : ℝ} (ha : 0<a) :
    ¬ IntegrableOn (fun ν => dominantTimeModel p ν X Y (spatialBudget X Y)) (Ioi a) := by
  intro hi
  have hr := hi.re
  apply undamped_term_not_integrable p (dominantChannel X Y) ha
  simpa only [dominant_time_model_delayed,sub_self,Complex.ofReal_re] using hr

theorem dominant_strict_integrable (p : Parity) {a X Y T : ℝ}
    (ha : 0<a) (hT : spatialBudget X Y<T) :
    IntegrableOn (fun ν => dominantTimeModel p ν X Y T) (Ioi a) := by
  have hi := (delayed_term_integrable p (dominantChannel X Y) ha (sub_pos.mpr hT)).ofReal (𝕜:=ℂ)
  simpa only [dominant_time_model_delayed] using hi

/-- L1 stability of the ordinary endpoint integral. This generic consumer
does not assert that a physical remainder has been constructed. -/
theorem endpoint_integral_stable (p : Parity) (X Y : ℝ) {a : ℝ} {f : ℝ → ℂ}
    (ha : 0<a)
    (hr : IntegrableOn (fun ν => f ν-dominantTimeModel p ν X Y (spatialBudget X Y)) (Ioi a)) :
    (∃ l : ℂ, Tendsto (fun B => ∫ ν in a..B,f ν) atTop (𝓝 l)) ∧
      ¬ IntegrableOn f (Ioi a) := by
  obtain ⟨l,hl⟩ := dominant_endpoint_improper p X Y ha
  have ht := intervalIntegral_tendsto_integral_Ioi a hr tendsto_id
  constructor
  · refine ⟨l+∫ ν in Ioi a,f ν-dominantTimeModel p ν X Y (spatialBudget X Y),?_⟩
    apply (hl.add ht).congr'
    filter_upwards [eventually_ge_atTop a] with B hB
    have hiR : IntervalIntegrable (fun ν => f ν-dominantTimeModel p ν X Y (spatialBudget X Y)) volume a B := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
      exact hr.mono_set (fun _ hν => hν.1)
    have hiM : IntervalIntegrable (fun ν => dominantTimeModel p ν X Y (spatialBudget X Y)) volume a B := by
      have hs : uIcc a B⊆Ioi (0:ℝ) := by
        rw [uIcc_of_le hB]
        exact fun _ hν => ha.trans_le hν.1
      have hc := (Complex.continuous_ofReal.comp_continuousOn
        ((delayed_term_continuous p (dominantChannel X Y) 0).mono hs)).intervalIntegrable (μ:=volume)
      simpa only [dominant_time_model_delayed,sub_self] using hc
    simp only [id_eq]
    rw [←intervalIntegral.integral_add hiM hiR]
    apply intervalIntegral.integral_congr
    intro ν _
    simp only
    ring
  · intro hf
    apply dominant_endpoint_nonabsolute p X Y ha
    apply (hf.sub hr).congr
    filter_upwards [] with ν
    simp only [Pi.sub_apply]
    ring

theorem strict_integral_stable (p : Parity) {a X Y T : ℝ} {f : ℝ → ℂ}
    (ha : 0<a) (hT : spatialBudget X Y<T)
    (hr : IntegrableOn (fun ν => f ν-dominantTimeModel p ν X Y T) (Ioi a)) :
    IntegrableOn f (Ioi a) := by
  apply ((dominant_strict_integrable p ha hT).add hr).congr
  filter_upwards [] with ν
  simp only [Pi.add_apply]
  ring

theorem remainder_integrable_from_bound {a C : ℝ} {r : ℝ → ℂ}
    (ha : 0<a) (hm : AEStronglyMeasurable r (volume.restrict (Ioi a)))
    (he : ∀ ν : ℝ, a≤ν → ‖r ν‖≤C/(ν*Real.sqrt ν)) :
    IntegrableOn r (Ioi a) := by
  apply ((RightJost.pia_endpoint_inverse_sqrt_integrable ha).const_mul C).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  simpa only [mul_one_div] using he ν hν.le

end RWZ.NIAHighFrequency
