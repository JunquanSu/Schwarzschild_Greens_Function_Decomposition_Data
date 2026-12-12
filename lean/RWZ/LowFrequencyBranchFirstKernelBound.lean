import RWZ.LowFrequencyBranchFirstKernelParts

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

theorem actual_primitive_difference_bound (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ t u : ℝ, 0 ≤ t → t ≤ u →
      ‖radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))-
        radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))‖ ≤
          D*(u-t)*(1+u)^(2*ell) := by
  obtain ⟨c,C,_hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  have hv : ‖speed σ‖=1 := by rcases hσ with rfl|rfl <;> simp [speed]
  refine ⟨C^(2*ell),by positivity,?_⟩
  intro t u ht htu
  have hd (a : ℝ) : HasDerivAt
      (fun b : ℝ => radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ b)))
      (speed σ*(exteriorAnalyticRho (exteriorRayPoint A 0 σ a))^(2*ell)) a :=
    low_frequency_amplitude_vertical_comp_derivative A σ a (actual_primitive_spatial_derivative ell (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ a).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA)))
  have hc : Continuous (fun a : ℝ => speed σ*(exteriorAnalyticRho (exteriorRayPoint A 0 σ a))^(2*ell)) :=
    continuous_const.mul ((actual_ray_rho_continuous hA).pow (2*ell))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hc.intervalIntegrable t u)
  rw [←hi]
  have hb (a : ℝ) (ha : a ∈ Ι t u) :
      ‖speed σ*(exteriorAnalyticRho (exteriorRayPoint A 0 σ a))^(2*ell)‖ ≤
        C^(2*ell)*(1+u)^(2*ell) := by
    rw [uIoc_of_le htu] at ha
    have ha0 : 0 ≤ a := ht.trans ha.1.le
    have hau : a ≤ u := ha.2
    have him : |(exteriorRayPoint A 0 σ a).im|=a := by
      rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg ha0]
    have hupper : ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ a)‖ ≤ C*(1+a) := by
      simpa only [him] using (hgeom (exteriorRayPoint A 0 σ a) (by simp [exterior_ray_re])).2
    rw [norm_mul,hv,one_mul,norm_pow]
    calc
      _ ≤ (C*(1+a))^(2*ell) := pow_le_pow_left₀ (norm_nonneg _) hupper _
      _ ≤ (C*(1+u))^(2*ell) := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hC.le) _
      _ = _ := mul_pow _ _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (sub_nonneg.mpr htu)] at h
  exact h.trans_eq (by ring)

/-- Sharp linear growth of the actual zero-frequency finite-kernel jet,
derived after exact integration by parts. No caller kernel-jet bound. -/
theorem actual_kernel_jet_linear_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ K : ℝ, 0 < K ∧ ∀ t u : ℝ, 0 ≤ t → t ≤ u →
      ‖deriv (fun s : ℂ => finiteKernel ell s A σ t u) 0‖ ≤ K*(u-t) := by
  obtain ⟨c,C,hc,_hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨D,hD,hB⟩ := actual_primitive_difference_bound ell hA hσ
  let r := fun a : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  let B := fun a : ℝ => radialPrimitive (2*ell) (r a)
  have lower (a : ℝ) (ha : 0 ≤ a) : c*(1+a) ≤ ‖r a‖ := by
    have him : |(exteriorRayPoint A 0 σ a).im|=a := by
      rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg ha]
    simpa only [him] using (hgeom (exteriorRayPoint A 0 σ a) (by simp [exterior_ray_re])).1
  refine ⟨2*D/c^(2*ell+1),by positivity,?_⟩
  intro t u ht htu
  have hu : 0 ≤ u := ht.trans htu
  have hut : 0 ≤ u-t := sub_nonneg.mpr htu
  have hru : 0 < ‖r u‖ := (mul_pos hc (by linarith)).trans_le (lower u hu)
  have hb (a : ℝ) (ha : a ∈ Ι t u) : ‖(B a-B t)/r a‖ ≤ (D/c)*(1+u)^(2*ell) := by
    rw [uIoc_of_le htu] at ha
    have ha0 : 0 ≤ a := ht.trans ha.1.le
    have hau : a ≤ u := ha.2
    have hra : 0 < ‖r a‖ := (mul_pos hc (by linarith)).trans_le (lower a ha0)
    rw [norm_div]
    calc
      _ ≤ (D*(a-t)*(1+a)^(2*ell))/‖r a‖ :=
        div_le_div_of_nonneg_right (hB t a ht ha.1.le) hra.le
      _ ≤ (D*(1+a)*(1+a)^(2*ell))/‖r a‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : a-t ≤ 1+a) hD.le) (by positivity)) hra.le
      _ ≤ (D*(1+a)*(1+a)^(2*ell))/(c*(1+a)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (lower a ha0)
      _ = (D/c)*(1+a)^(2*ell) := by field_simp [show 1+a ≠ 0 by linarith]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : 1+a ≤ 1+u) _) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hi
  rw [actual_kernel_jet_parts ell hell hA hσ t u htu,norm_mul,norm_neg,norm_div,norm_pow]
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  change (2/‖r u‖^(2*ell))*‖∫ a in t..u,(B a-B t)/r a‖ ≤ _
  calc
    _ ≤ (2/‖r u‖^(2*ell))*(((D/c)*(1+u)^(2*ell))*(u-t)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ (2/(c*(1+u))^(2*ell))*(((D/c)*(1+u)^(2*ell))*(u-t)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_left₀ (by positivity) (lower u hu) _)) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ]; field_simp [hc.ne',show 1+u ≠ 0 by linarith]; ring

end RWZ.LowFrequencyBranchFirst.Frequency
