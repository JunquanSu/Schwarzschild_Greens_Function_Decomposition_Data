import RWZ.LowFrequencyBranchFirstFreeDensity

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem actual_free_ratio_square_bound (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ a u : ℝ, 0 ≤ a → a ≤ u →
        ‖(SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)))^2‖ ≤ B := by
  obtain ⟨B,hB,hM⟩ := low_frequency_amplitude_actual_vertical_reference_ratio ell A hA
  obtain ⟨D,_hD,hphase⟩ := Far.actual_relative_phase_real_bound A hA
  refine ⟨B^2*Real.exp D,by positivity,?_⟩
  have hν1 : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hν1,hM,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A]
    with ν hν hνle hratio hroot
  intro σ hσ a u ha hau
  have hZ (b : ℝ) : exteriorRayPoint A 0 σ b ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ b).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  rw [Far.actual_free_ratio ell (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν)))
    (hZ u) (hZ a) (hroot _ (hZ a) (by simp [exterior_ray_re])),norm_mul,norm_pow,Complex.norm_exp]
  have he : (2*(-(ν:ℂ))*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-
      Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1))).re ≤ D := by
    convert hphase σ hσ ν a u hν.le hνle ha hau using 1
    congr 1
    ring
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hratio σ hσ a u ha hau) 2)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)

/-- The finite lower endpoint has a uniform inverse-cube tail. Its
apparent 1/s was removed by the actual FREE kernel factorization; the
bound still concerns the actual physical radial curve and residual. -/
theorem actual_endpoint_density_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ u : ℝ, t ≤ u →
      ‖endpointDensity ell (-(ν:ℂ)) A σ t u‖ ≤ C/(1+u)^3 := by
  obtain ⟨B,hB,hfree⟩ := actual_free_ratio_square_bound ell hA
  obtain ⟨D,hD,hres⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  let rt := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let U := ‖SphericalVolterraPrimitive.kernelUnit ell 0‖+1
  have hU : 0 < U := by dsimp [U];positivity
  have hunit : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ‖SphericalVolterraPrimitive.kernelUnit ell (-(ν:ℂ)*rt)‖ ≤ U := by
    have hw : ContinuousAt (fun ν : ℝ => -(ν:ℂ)*rt) 0 := by fun_prop
    have hc0 : ContinuousAt (SphericalVolterraPrimitive.kernelUnit ell) (-(0:ℂ)*rt) := by
      simpa only [neg_zero,zero_mul] using
        (SphericalVolterraPrimitive.kernel_unit_analytic ell (by omega)).continuousAt
    have hc : ContinuousAt (fun ν : ℝ => SphericalVolterraPrimitive.kernelUnit ell (-(ν:ℂ)*rt)) 0 :=
      hc0.comp (f:=fun ν : ℝ => -(ν:ℂ)*rt) hw
    have he := hc.norm.eventually (eventually_lt_nhds (show
      ‖SphericalVolterraPrimitive.kernelUnit ell (-(0:ℂ)*rt)‖ < U from by
        simp only [neg_zero,zero_mul];dsimp [U];linarith))
    exact (he.mono (fun _ h => h.le)).filter_mono nhdsWithin_le_nhds
  refine ⟨(‖rt‖+1)*U*B*D,by positivity,?_⟩
  filter_upwards [hfree,hres,hunit] with ν hf hr hu
  intro u htu
  have hu0 : 0 ≤ u := ht.trans htu
  have hv : ‖speed σ‖=1 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hR := hr u hu0
  simp only [lowFrequencyAmplitudeVerticalR,norm_mul,norm_pow,hv,one_pow,one_mul] at hR
  unfold endpointDensity
  rw [norm_mul,norm_mul,norm_mul,norm_mul,hv,one_mul]
  calc
    _ ≤ ((‖rt‖+1)*U*B)*(D/(1+u)^3) := mul_le_mul
      (mul_le_mul (mul_le_mul (by linarith : ‖rt‖ ≤ ‖rt‖+1) hu (norm_nonneg _) (by positivity))
        (hf σ hσ t u ht htu) (norm_nonneg _) (by positivity)) hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RWZ.LowFrequencyBranchFirst.FreePath
