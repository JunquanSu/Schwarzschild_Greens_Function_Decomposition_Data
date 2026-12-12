import RWZ.LowFrequencyBranchFirstFreeBounds

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_nia_endpoint_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, Continuous (endpointDensity ell (-(ν:ℂ)) A σ t) := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hν hreg
  intro t
  have hs : -(ν:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν))
  have hv : (speed σ)^2=(-1:ℂ) := by rcases hσ with rfl|rfl <;> simp [speed,Complex.I_sq]
  have hR : Continuous (fun u : ℝ => lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ))
      (exteriorRayPoint A 0 σ u)) := by
    apply hreg.2.2.1.neg.congr
    intro u
    simp only [lowFrequencyAmplitudeVerticalR,hv,neg_one_mul,neg_neg]
  have hf := ((Far.free_mode_ray_continuous ell hs (σ:=σ) hA).div_const
    (SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))).pow 2
  exact (continuous_const.mul hf).mul hR

/-- The actual finite lower endpoint is an ordinary L1 error with a
uniform tail bound, not a term deleted by asymptotic notation. -/
theorem actual_endpoint_tail (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ T : ℝ, t ≤ T →
      IntegrableOn (endpointDensity ell (-(ν:ℂ)) A σ t) (Ioi T) ∧
      ‖∫ u : ℝ in Ioi T,endpointDensity ell (-(ν:ℂ)) A σ t u‖ ≤
        C*(1+Real.log (1+T)+1)/(1+T)^2 := by
  obtain ⟨C,hC,hbound⟩ := actual_endpoint_density_bound ell hell hA hσ ht
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,actual_nia_endpoint_continuous ell hell hA hσ] with ν hb hc
  intro T htT
  have hT : 0 ≤ T := ht.trans htT
  have hw0 := Far.log_weight_cube_tail (by norm_num : (0:ℝ)≤1) hT
  let W := fun u : ℝ => C*((1+Real.log (1+u))/(1+u)^3)
  have hw : IntegrableOn W (Ioi T) := hw0.1.const_mul C
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T), ‖endpointDensity ell (-(ν:ℂ)) A σ t u‖ ≤ W u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hT.trans hu.le
    calc
      _ ≤ C/(1+u)^3 := hb u (htT.trans hu.le)
      _ ≤ W u := by
        dsimp [W]
        have hlog : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
        have hh : C/(1+u)^3 ≤ C*((1+Real.log (1+u))/(1+u)^3) := by
          rw [←mul_div_assoc]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        exact hh
  have hi := hw.mono' (hc t).aestronglyMeasurable.restrict hle
  refine ⟨hi,(norm_integral_le_of_norm_le hw hle).trans ?_⟩
  change (∫ u : ℝ in Ioi T,C*((1+Real.log (1+u))/(1+u)^3)) ≤ _
  rw [MeasureTheory.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hw0.2 hC.le).trans_eq (by ring)

theorem actual_matched_endpoint_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖∫ u : ℝ in Ioi (R^2),
      endpointDensity ell (-(1/R^3:ℝ):ℂ) A σ t u‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,he⟩ := actual_endpoint_tail ell hell hA hσ ht
  have hlim := Far.matched_majorant_tendsto hC.le (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
  have hb : ∀ᶠ R : ℝ in atTop,
      0 ≤ R^3*‖∫ u : ℝ in Ioi (R^2),endpointDensity ell (-(1/R^3:ℝ):ℂ) A σ t u‖ ∧
      R^3*‖∫ u : ℝ in Ioi (R^2),endpointDensity ell (-(1/R^3:ℝ):ℂ) A σ t u‖ ≤ Far.matchedMajorant C 0 1 R := by
    filter_upwards [eventually_ge_atTop (1:ℝ),Far.cubic_frequency_tendsto.eventually he,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hh htR
    constructor
    · positivity
    · simpa only [Far.matchedMajorant,zero_mul,zero_div,add_zero] using
        mul_le_mul_of_nonneg_left (hh (R^2) htR).2 (show 0 ≤ R^3 by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hlim

end RWZ.LowFrequencyBranchFirst.FreePath
