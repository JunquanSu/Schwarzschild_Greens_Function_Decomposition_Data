import RWZ.ExteriorJostParameter

/-! Spatial estimates needed for the real damped-domain overlap. These
are additional actual-Q results, not a contour-identification premise. -/
namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Metric Complex
open scoped Topology

theorem right_far_sector {X : ℂ} (hr : 0 ≤ X.re) (hn : 0 < ‖X‖) : exteriorFarSector X := by
  by_cases ha : X.re > ‖X‖/2
  · exact Or.inl ha
  · apply Or.inr
    by_contra hb
    have ha' : X.re ≤ ‖X‖/2 := not_lt.mp ha
    have hb' : |X.im| ≤ ‖X‖/2 := not_lt.mp hb
    have ha2 := pow_le_pow_left₀ hr ha' 2
    have hb2 := pow_le_pow_left₀ (abs_nonneg X.im) hb' 2
    rw [sq_abs] at hb2
    have he := Complex.normSq_eq_norm_sq X
    rw [Complex.normSq_apply] at he
    nlinarith

theorem right_far_domain : ∃ R : ℝ, 8 < R ∧ ∀ X : ℂ,
    0 ≤ X.re → R ≤ ‖X‖ → X ∈ exteriorFarDomain := by
  obtain ⟨R,hR,hb⟩ := exterior_far_sector_threshold
  refine ⟨R,hR,?_⟩
  intro X hX hn
  exact hb X hn (right_far_sector hX (by linarith))

theorem large_real_vertical_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R C : ℝ, 8 < R ∧ 0 < C ∧ ∀ h σ : ℝ, R ≤ h → (σ = 1 ∨ σ = -1) →
      (∫ t in Ioi (0:ℝ), exteriorVerticalDensity p ell h σ t) ≤ C/h := by
  obtain ⟨R,hR,hdom⟩ := right_far_domain
  obtain ⟨A,hA,hq⟩ := exterior_physical_tail p ell hell
  refine ⟨R,2*A,hR,by positivity,?_⟩
  intro h σ hhR hσ
  have hh : 0 < h := by linarith
  have hc := exterior_vertical_density_continuous p ell hell hh σ
  have hpt (t : ℝ) : exteriorRayPoint h 0 σ t ∈ exteriorFarDomain := by
    have hr : (exteriorRayPoint h 0 σ t).re = h := by simp only [exterior_ray_re,zero_mul,add_zero]
    apply hdom
    · rw [hr]; exact hh.le
    · exact hhR.trans (by simpa only [hr] using Complex.re_le_norm (exteriorRayPoint h 0 σ t))
  have hb (t : ℝ) : exteriorVerticalDensity p ell h σ t ≤ A/h^2 := by
    have hn : h ≤ ‖exteriorRayPoint h 0 σ t‖ := by
      simpa only [exterior_ray_re,zero_mul,add_zero] using Complex.re_le_norm (exteriorRayPoint h 0 σ t)
    exact (hq _ (hpt t)).trans
      (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hh) (pow_le_pow_left₀ hh.le hn 2))
  have hfinite : (∫ t in (0:ℝ)..h, exteriorVerticalDensity p ell h σ t) ≤ A/h := by
    calc
      _ ≤ ∫ _t in (0:ℝ)..h, A/h^2 := intervalIntegral.integral_mono_on hh.le
        (hc.intervalIntegrable 0 h) (intervalIntegrable_const) (fun t _ => hb t)
      _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; field_simp; ring
  have htail (t : ℝ) (ht : t ∈ Ioi h) : exteriorVerticalDensity p ell h σ t ≤ A/t^2 := by
    have ht0 := hh.trans ht
    have hn : t ≤ ‖exteriorRayPoint h 0 σ t‖ := by
      have he := Complex.abs_im_le_norm (exteriorRayPoint h 0 σ t)
      rwa [exterior_ray_abs_im h 0 hσ ht0.le] at he
    exact (hq _ (hpt t)).trans
      (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos ht0) (pow_le_pow_left₀ ht0.le hn 2))
  obtain ⟨hit,hbt⟩ := exterior_tail_integral_majorized hh hc.continuousOn
    (fun _ _ => exterior_vertical_density_nonneg p ell h σ _) htail
  have hif : IntegrableOn (exteriorVerticalDensity p ell h σ) (Ioc (0:ℝ) h) :=
    (hc.intervalIntegrable 0 h).1
  have hsplit : (∫ t in Ioi (0:ℝ), exteriorVerticalDensity p ell h σ t) =
      (∫ t in (0:ℝ)..h, exteriorVerticalDensity p ell h σ t)+
        ∫ t in Ioi h, exteriorVerticalDensity p ell h σ t := by
    rw [←Ioc_union_Ioi_eq_Ioi hh.le,setIntegral_union _ measurableSet_Ioi hif hit,
      intervalIntegral.integral_of_le hh.le]
    exact disjoint_left.mpr (fun t ht hu => not_lt_of_ge ht.2 hu)
  rw [hsplit]
  exact (add_le_add hfinite hbt).trans_eq (by ring)

theorem large_real_total_mass (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ R C : ℝ, 8 < R ∧ 0 < C ∧ ∀ h σ : ℝ, R ≤ h → (σ = 1 ∨ σ = -1) →
      mass (rayPotential p ell h σ) ≤ C/h := by
  obtain ⟨R,A,hR,hA,hb⟩ := large_real_vertical_integral p ell hell
  refine ⟨R,2*A,hR,by positivity,?_⟩
  intro h σ hhR hσ
  have hh : 0 < h := by linarith
  have hσn : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [ray_total_mass p ell hell hh hσ]
  exact (add_le_add (hb h σ hhR hσ) (hb h (-σ) hhR hσn)).trans_eq (by ring)

end RWZ.ExteriorJost
