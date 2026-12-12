import RWZ.ExteriorInversePeriod

namespace RWZ
open Real Complex Set Metric Filter MeasureTheory
open scoped Topology

noncomputable def exteriorVerticalDensity (p : Parity) (ell : ℕ) (h σ t : ℝ) : ℝ :=
  ‖exteriorPotential p ell (exteriorRayPoint h 0 σ t)‖

theorem exterior_vertical_density_nonneg (p : Parity) (ell : ℕ) (h σ t : ℝ) :
    0 ≤ exteriorVerticalDensity p ell h σ t := norm_nonneg _

theorem exterior_vertical_density_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (σ : ℝ) : Continuous (exteriorVerticalDensity p ell h σ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hr : exteriorRayPoint h 0 σ t ∈ exteriorAnalyticDomain := by
    left
    change 0 < (exteriorRayPoint h 0 σ t).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hh
  exact (((exterior_potential_analytic p ell hell _ hr).continuousAt).comp
    (show ContinuousAt (exteriorRayPoint h 0 σ) t by unfold exteriorRayPoint; fun_prop)).norm

theorem exterior_tail_integral_majorized {f : ℝ → ℝ} {B C : ℝ} (hB : 0 < B)
    (hc : ContinuousOn f (Ioi B)) (hn : ∀ t ∈ Ioi B, 0 ≤ f t)
    (hb : ∀ t ∈ Ioi B, f t ≤ C/t^2) :
    IntegrableOn f (Ioi B) ∧ (∫ t in Ioi B, f t) ≤ C/B := by
  obtain ⟨hi,he⟩ := exterior_inverse_square_integrable hB C
  have hf : IntegrableOn f (Ioi B) := by
    apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hn t ht)] using hb t ht
  refine ⟨hf,?_⟩
  rw [←he]
  exact integral_mono_ae hf hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t ht)

/-- The physical finite vertical contribution is bounded by C/h using
the actual compact radial image and actual quadratic critical identity. -/
theorem exterior_vertical_compact_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ h σ : ℝ, 0 < h → h ≤ 1 → (σ = 1 ∨ σ = -1) →
      (∫ t in (0:ℝ)..B, exteriorVerticalDensity p ell h σ t) ≤ K/h := by
  obtain ⟨D,hD,hbound⟩ := exterior_physical_compact_majorant p ell hell B hB
  obtain ⟨K,hK,hperiod⟩ := exterior_majorant_finite_interval hB
  refine ⟨D*K,mul_pos hD hK,?_⟩
  intro h σ hh hh1 hσ
  have hc := exterior_vertical_density_continuous p ell hell hh σ
  have hm := exterior_majorant_continuous hh
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) :
      exteriorVerticalDensity p ell h σ t ≤ D*exteriorPoissonMajorant h t := by
    have hpr : 0 < (exteriorRayPoint h 0 σ t).re := by
      simpa only [exterior_ray_re,zero_mul,add_zero] using hh
    have hr1 : (exteriorRayPoint h 0 σ t).re ≤ 1 := by
      simpa only [exterior_ray_re,zero_mul,add_zero] using hh1
    have him : |(exteriorRayPoint h 0 σ t).im| ≤ B := by
      rw [exterior_ray_abs_im h 0 hσ ht.1]
      exact ht.2
    have hb := hbound _ hpr hr1 him
    have hb' : exteriorVerticalDensity p ell h σ t ≤ D*exteriorPoissonMajorant h (σ*t) := by
      simpa only [exteriorVerticalDensity,exteriorRayPoint,zero_mul,add_zero,
        exteriorPoissonMajorant,div_eq_mul_inv] using hb
    have he : exteriorPoissonMajorant h (σ*t) = exteriorPoissonMajorant h t := by
      rcases hσ with rfl|rfl
      · simp
      · simpa only [neg_one_mul] using exterior_majorant_even h t
    simpa only [he] using hb'
  calc
    _ ≤ ∫ t in (0:ℝ)..B, D*exteriorPoissonMajorant h t :=
      intervalIntegral.integral_mono_on hB (hc.intervalIntegrable _ _)
        ((continuous_const.mul hm).intervalIntegrable _ _) hp
    _ = D*(∫ t in (0:ℝ)..B, exteriorPoissonMajorant h t) := intervalIntegral.integral_const_mul _ _
    _ ≤ D*(K/h) := mul_le_mul_of_nonneg_left (hperiod h hh) hD.le
    _ = _ := by ring

/-- Appendix A exterior C/h estimate, for the ACTUAL physical RW/Z
potential and BOTH physical spatial banks. All inverse, pole, critical,
compact and far-tail controls have been constructed in prior modules. -/
theorem exterior_physical_vertical_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ h σ : ℝ, 0 < h → h ≤ 1 → (σ = 1 ∨ σ = -1) →
      IntegrableOn (exteriorVerticalDensity p ell h σ) (Ioi 0) ∧
        (∫ t in Ioi (0:ℝ), exteriorVerticalDensity p ell h σ t) ≤ C/h := by
  obtain ⟨B,hB,hdom⟩ := exterior_ray_far_domain
  have hB0 : 0 < B := by linarith
  obtain ⟨F,hF,hfar⟩ := exterior_far_physical_tail p ell hell
  obtain ⟨K,hK,hcompact⟩ := exterior_vertical_compact_integral p ell hell B hB0.le
  refine ⟨K+F/B,by positivity,?_⟩
  intro h σ hh hh1 hσ
  have hc := exterior_vertical_density_continuous p ell hell hh σ
  have hhabs : |h| ≤ 1 := by rwa [abs_of_pos hh]
  have hb (t : ℝ) (ht : t ∈ Ioi B) : exteriorVerticalDensity p ell h σ t ≤ F/t^2 := by
    have hx := hdom h 0 σ t hhabs (by norm_num) hσ ht
    have ht0 : 0 < t := hB0.trans ht
    have hn : t ≤ ‖exteriorRayPoint h 0 σ t‖ := by
      have hh := Complex.abs_im_le_norm (exteriorRayPoint h 0 σ t)
      rwa [exterior_ray_abs_im h 0 hσ ht0.le] at hh
    rw [exteriorVerticalDensity,exterior_potential_far p ell _ hx]
    apply (hfar _ hx).trans
    exact div_le_div_of_nonneg_left hF.le (sq_pos_of_pos ht0) (pow_le_pow_left₀ ht0.le hn 2)
  obtain ⟨hit,hbt⟩ := exterior_tail_integral_majorized hB0 hc.continuousOn
    (fun t _ => exterior_vertical_density_nonneg p ell h σ t) hb
  have hif : IntegrableOn (exteriorVerticalDensity p ell h σ) (Ioc (0:ℝ) B) :=
    (hc.intervalIntegrable 0 B).1
  have hi : IntegrableOn (exteriorVerticalDensity p ell h σ) (Ioi (0:ℝ)) := by
    rw [←Ioc_union_Ioi_eq_Ioi hB0.le]
    exact hif.union hit
  refine ⟨hi,?_⟩
  have hsplit : (∫ t in Ioi (0:ℝ), exteriorVerticalDensity p ell h σ t) =
      (∫ t in (0:ℝ)..B, exteriorVerticalDensity p ell h σ t)+
        ∫ t in Ioi B, exteriorVerticalDensity p ell h σ t := by
    rw [←Ioc_union_Ioi_eq_Ioi hB0.le,setIntegral_union _ measurableSet_Ioi hif hit,
      intervalIntegral.integral_of_le hB0.le]
    exact disjoint_left.mpr (fun t ht hu => not_lt_of_ge ht.2 hu)
  rw [hsplit]
  have hscale : F/B ≤ (F/B)/h := by
    apply (le_div_iff₀ hh).mpr
    exact mul_le_of_le_one_right (by positivity) hh1
  calc
    _ ≤ K/h+F/B := add_le_add (hcompact h σ hh hh1 hσ) hbt
    _ ≤ K/h+(F/B)/h := add_le_add_left hscale _
    _ = _ := by ring

end RWZ
