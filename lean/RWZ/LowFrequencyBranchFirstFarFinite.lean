import RWZ.LowFrequencyBranchFirstFarDensity

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

theorem free_mode_ray_continuous (ell : ℕ) {s : ℂ} (hs : s ≠ 0) {A σ : ℝ} (hA : 0 < A) :
    Continuous (fun a : ℝ => SphericalVolterraPrimitive.freeMode ell
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))) := by
  have hr := Frequency.actual_ray_rho_continuous (σ:=σ) hA
  have ha : Continuous (fun a : ℝ => s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)) :=
    continuous_const.mul hr
  have hn (a : ℝ) : s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a) ≠ 0 := by
    apply mul_ne_zero hs
    exact exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ a).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  unfold SphericalVolterraPrimitive.freeMode SphericalVolterraPrimitive.m SphericalVolterraPrimitive.P
  exact ((ha.neg.cexp).mul ((lowFrequencyAmplitudeComplexPolynomial ell).continuous.comp ha)).div
    (ha.pow ell) (fun a => pow_ne_zero _ (hn a))

theorem actual_nia_integrands_continuous (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ u : ℝ,
      Continuous (fun a : ℝ => (lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ a)^2) ∧
      Continuous (fun a : ℝ =>
        (SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)))^2*
            lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))) := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A] with ν hν hroot
  intro σ _hσ u
  have hs : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν))
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hp (a : ℝ) := hroot _ (hZ a) (by simp [exterior_ray_re])
  have hm (a : ℝ) : lowFrequencyAmplitudeVerticalM ell ν A σ a ≠ 0 :=
    low_frequency_amplitude_sheet_reference_ne_zero ell _ _ (hZ a) (hp a)
  have hf (a : ℝ) := actual_free_mode_nonzero ell hs (hZ a) (hp a)
  have hr (a : ℝ) := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hrc := Frequency.actual_ray_rho_continuous (σ:=σ) hA
  have hF : Continuous (fun a : ℝ => lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))) :=
    continuous_const.sub (continuous_const.div hrc hr)
  exact ⟨(continuous_const.div (low_frequency_amplitude_vertical_M_continuous ell ν hA) hm).pow 2,
    ((continuous_const.div (free_mode_ray_continuous ell hs hA) hf).pow 2).mul hF⟩

/-- Literal difference of the same true NIA kernel and the free
equation term on its actual radial curve. Ordinary finite integrability
is derived before subtracting the two integrals. -/
theorem actual_kernel_error_identity (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ, t ≤ u →
      lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-freeRayKernel ell (-(ν:ℂ)) A σ t u =
        ∫ a in t..u,differenceDensity ell ν A σ u a := by
  filter_upwards [actual_nia_integrands_continuous ell A hA,actual_difference_density_dictionary ell A hA]
    with ν hc he
  intro σ hσ t u htu
  rw [lowFrequencyAmplitudeVerticalKernel,max_eq_right htu,freeRayKernel]
  change (∫ a in t..u,(lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ a)^2)-_ = _
  rw [←intervalIntegral.integral_sub ((hc σ hσ u).1.intervalIntegrable t u)
    ((hc σ hσ u).2.intervalIntegrable t u)]
  apply intervalIntegral.integral_congr
  intro a _
  exact he σ hσ u a

theorem finite_log_weight_integral {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (C : ℝ) :
    (∫ a : ℝ in t..u,C/(1+a))=C*(Real.log (1+u)-Real.log (1+t)) := by
  have hc : ContinuousOn (fun a : ℝ => C/(1+a)) (Icc t u) := by
    apply continuousOn_const.div (continuous_const.add continuous_id).continuousOn
    intro a ha
    have hh : t ≤ a := ha.1
    change 1+a ≠ 0
    linarith
  have hd (a : ℝ) (ha : a ∈ uIcc t u) :
      HasDerivAt (fun a : ℝ => C*Real.log (1+a)) (C/(1+a)) a := by
    rw [uIcc_of_le htu] at ha
    have hh : t ≤ a := ha.1
    have hn : 1+a ≠ 0 := by linarith
    simpa only [one_div,mul_one,zero_add] using
      ((((hasDerivAt_const a (1:ℝ)).add (hasDerivAt_id a)).log hn).const_mul C)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc htu)
  exact hi.trans (by ring)

/-- Derived uniform actual TRUE-kernel versus free-path comparison,
at NONZERO frequencies and arbitrary long physical NIA ray intervals.
It is an error estimate, not a model-as-physical identification. -/
theorem actual_kernel_error_bound (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C0 C1 L : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ, 0 ≤ t → t ≤ u →
        ‖lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-freeRayKernel ell (-(ν:ℂ)) A σ t u‖ ≤
          C0*(Real.log (1+u)-Real.log (1+t))+C1*ν*(u-t)*(L+Real.log (1+u)) := by
  obtain ⟨C0,C1,L,hC0,hC1,hL,hb⟩ := actual_difference_density_bound ell A hA
  refine ⟨C0,C1,L,hC0,hC1,hL,?_⟩
  filter_upwards [hb,actual_kernel_error_identity ell A hA] with ν hbound he
  intro σ hσ t u ht htu
  rw [he σ hσ t u htu]
  let W : ℝ → ℝ := fun a => C0/(1+a)+C1*ν*(L+Real.log (1+u))
  have hc : ContinuousOn (fun a : ℝ => C0/(1+a)) (Icc t u) := by
    apply continuousOn_const.div (continuous_const.add continuous_id).continuousOn
    intro a ha
    have hh : t ≤ a := ha.1
    change 1+a ≠ 0
    linarith
  have hw : IntegrableOn W (Ioc t u) :=
    (hc.add continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb' : ∀ᵐ a : ℝ ∂volume.restrict (Ioc t u), ‖differenceDensity ell ν A σ u a‖ ≤ W a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact hbound σ hσ a u (ht.trans ha.1.le) ha.2
  rw [intervalIntegral.integral_of_le htu]
  have hn := norm_integral_le_of_norm_le hw hb'
  have hwi : IntervalIntegrable W volume t u := (intervalIntegrable_iff_integrableOn_Ioc_of_le htu).mpr hw
  calc
    _ ≤ ∫ a in Ioc t u,W a := hn
    _ = ∫ a in t..u,W a := (intervalIntegral.integral_of_le htu).symm
    _ = _ := by
      unfold W
      rw [intervalIntegral.integral_add (hc.intervalIntegrable_of_Icc htu) intervalIntegrable_const,
        finite_log_weight_integral ht htu C0,intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

end RWZ.LowFrequencyBranchFirst.Far
