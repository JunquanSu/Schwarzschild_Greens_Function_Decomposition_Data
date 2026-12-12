import RWZ.LowFrequencyBranchFirstBounds

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def actualRemainderDensity (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*
    radialRemainder (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))

theorem actual_remainder_continuous (ell : ℕ) {A σ : ℝ} (hA : 0 < A) (t : ℝ) :
    Continuous (actualRemainderDensity ell A σ t) := by
  let r := fun u : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hZ (u : ℝ) : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (u : ℝ) : r u ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ u)).1
  have hc : Continuous r := continuous_iff_continuousAt.mpr (fun u =>
    (low_frequency_amplitude_vertical_comp_derivative A σ u
      (low_frequency_amplitude_sheet_rho_derivative _ (hZ u))).continuousAt)
  have hp : Continuous (fun u => radialPrimitive (2*ell) (r u)) :=
    continuous_iff_continuousAt.mpr (fun u =>
      (low_frequency_amplitude_vertical_comp_derivative A σ u
        (actual_primitive_spatial_derivative ell (hZ u))).continuousAt)
  have hF : Continuous (fun u => lowFrequencyAmplitudeF (r u)) :=
    continuous_const.sub (continuous_const.div hc hr)
  have he (u : ℝ) : radialRemainder (2*ell) (r t) (r u) =
      ((2*ell+1:ℕ):ℂ)*(radialPrimitive (2*ell) (r u)-radialPrimitive (2*ell) (r t))/
        (r u)^(2*ell+2)-1/r u := by
    rw [exact_radial_subtraction (2*ell) (r t) (hr u)]
    ring
  have hrem : Continuous (fun u => radialRemainder (2*ell) (r t) (r u)) := by
    have hh : Continuous (fun u => ((2*ell+1:ℕ):ℂ)*
        (radialPrimitive (2*ell) (r u)-radialPrimitive (2*ell) (r t))/(r u)^(2*ell+2)-1/r u) :=
      ((continuous_const.mul (hp.sub continuous_const)).div (hc.pow (2*ell+2))
      (fun u => pow_ne_zero _ (hr u))).sub (continuous_const.div hc hr)
    exact hh.congr (fun u => (he u).symm)
  exact (continuous_const.mul hF).mul hrem

/-- An actual automatic cutoff and an L1 inverse-square majorant, on
BOTH real vertical ray parameters. No caller tail bound is assumed. -/
theorem actual_remainder_tail_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U C : ℝ, 0 ≤ U ∧ t ≤ U ∧ 0 < C ∧ ∀ u : ℝ, U ≤ u →
      ‖actualRemainderDensity ell A σ t u‖ ≤ C/(1+u)^2 := by
  obtain ⟨c,C0,hc,_hC0,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  let U := max 0 (max t (2/c))
  let a := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  let D := ((2*ell:ℕ):ℝ)+1
  let B := D*(D+Real.pi+‖radialPrimitive (2*ell) a‖)
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,2*B/c^2,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    by positivity,?_⟩
  intro u hu
  have hu0 : 0 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2/c ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hline : (exteriorRayPoint A 0 σ u).re=A := by simp [exterior_ray_re]
  have him : |(exteriorRayPoint A 0 σ u).im|=u := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu0]
  have hl : c*(1+u) ≤ ‖r‖ := by simpa only [him] using (hgeom _ hline).1
  have hr : 2 ≤ ‖r‖ := by
    have hh := (div_le_iff₀ hc).mp hu2
    nlinarith
  have hF : ‖lowFrequencyAmplitudeF r‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖1/r‖ := norm_sub_le _ _
      _ = 1+1/‖r‖ := by simp [norm_div]
      _ ≤ 2 := by
        have hh : 1/‖r‖ ≤ 1 := (div_le_one₀ (by linarith : 0 < ‖r‖)).mpr (by linarith)
        linarith
  have hv : ‖speed σ‖=1 := by rcases hσ with rfl|rfl <;> simp [speed]
  have hb : ‖radialRemainder (2*ell) a r‖ ≤ B/‖r‖^2 :=
    radial_remainder_bound (2*ell) (by omega) a hr
  change ‖speed σ*lowFrequencyAmplitudeF r*radialRemainder (2*ell) a r‖ ≤ _
  rw [norm_mul,norm_mul,hv,one_mul]
  calc
    _ ≤ 2*(B/‖r‖^2) := mul_le_mul hF hb (norm_nonneg _) (by norm_num)
    _ ≤ 2*(B/(c*(1+u))^2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hB.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hl 2)) (by norm_num)
    _ = _ := by field_simp; ring

/-- Genuine Bochner integrability of the SUBTRACTED actual jet density.
This says nothing about the unsubtracted frequency derivative. -/
theorem actual_remainder_integrable_tail (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ t ≤ U ∧
      IntegrableOn (actualRemainderDensity ell A σ t) (Ioi U) := by
  obtain ⟨U,C,hU,ht,hC,hbound⟩ := actual_remainder_tail_bound ell hell hA hσ t
  have hw : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi 0) := by
    simpa only [mul_one_div] using spherical_sheet_weight_integral.1.const_mul C
  have hwi := hw.mono_set (show Ioi U ⊆ Ioi (0:ℝ) by intro u hu; exact lt_of_le_of_lt hU hu)
  refine ⟨U,hU,ht,hwi.mono' (actual_remainder_continuous ell hA t).aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hbound u hu.le

end RWZ.LowFrequencyBranchFirst
