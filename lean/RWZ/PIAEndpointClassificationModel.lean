import RWZ.PIAEndpointConsumerIntegral

namespace RWZ
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem nonintegrable_of_integrable_sub {f g : ℝ → ℂ} {A : Set ℝ}
    (hg : ¬ IntegrableOn g A) (he : IntegrableOn (f-g) A) :
    ¬ IntegrableOn f A := by
  intro hf
  apply hg
  have h := hf.sub he
  simpa only [sub_sub_cancel] using h

/-- Absolute integrability of cos(bx)/x would make cos(bx)^2/x integrable.
Its double-angle identity would then force log(B/a) to have a finite limit,
contradicting log(B/a)->infinity. This is a model statement, not an actual
physical-strength asymptotic. -/
theorem cosine_over_x_not_integrable {a b : ℝ} (ha : 0<a) (hb : b≠0) :
    ¬ IntegrableOn (fun x : ℝ => Real.cos (b*x)/x) (Ioi a) := by
  intro habs
  have hsq : IntegrableOn (fun x : ℝ => Real.cos (b*x)^2/x) (Ioi a) := by
    apply habs.norm.mono' (by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0<x := ha.trans hx
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg _),abs_of_pos hx0,
      Real.norm_eq_abs,abs_div,abs_of_pos hx0]
    apply div_le_div_of_nonneg_right ?_ hx0.le
    have hc := Real.abs_cos_le_one (b*x)
    have hn := abs_nonneg (Real.cos (b*x))
    nlinarith only [hc,hn,sq_abs (Real.cos (b*x))]
  obtain ⟨l,hl⟩ := cosine_over_x_converges a (2*b) ha (mul_ne_zero (by norm_num) hb)
  have hi := intervalIntegral_tendsto_integral_Ioi a hsq tendsto_id
  have hfinite := (hi.const_mul 2).sub hl
  have hlog : Tendsto (fun B : ℝ => Real.log (B/a)) atTop
      (𝓝 (2*(∫ x : ℝ in Ioi a, Real.cos (b*x)^2/x)-l)) := by
    apply hfinite.congr'
    filter_upwards [eventually_ge_atTop a] with B hB
    have hB0 : 0<B := ha.trans_le hB
    have hn (x : ℝ) (hx : x∈uIcc a B) : x≠0 := by
      rw [uIcc_of_le hB] at hx
      exact (ha.trans_le hx.1).ne'
    have hi1 : IntervalIntegrable (fun x : ℝ => Real.cos (b*x)^2/x) volume a B :=
      ((by fun_prop : ContinuousOn (fun x : ℝ => Real.cos (b*x)^2) (uIcc a B)).div
        continuousOn_id hn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x : ℝ => Real.cos ((2*b)*x)/x) volume a B :=
      ((by fun_prop : ContinuousOn (fun x : ℝ => Real.cos ((2*b)*x)) (uIcc a B)).div
        continuousOn_id hn).intervalIntegrable
    change 2*(∫ x in a..B,Real.cos (b*x)^2/x)-
      (∫ x in a..B,Real.cos ((2*b)*x)/x)=Real.log (B/a)
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (hi1.const_mul 2) hi2]
    have he : (fun x : ℝ => 2*(Real.cos (b*x)^2/x)-Real.cos ((2*b)*x)/x)=
        fun x : ℝ => 1/x := by
      funext x
      rw [show (2*b)*x=2*(b*x) by ring,Real.cos_two_mul]
      ring
    rw [he,integral_one_div_of_pos ha hB0]
  exact (not_tendsto_nhds_of_tendsto_atTop
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)) _) hlog

end RWZ
