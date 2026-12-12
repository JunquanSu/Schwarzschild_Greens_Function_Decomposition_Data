import RWZ.LowFrequencyBranchFirstZeroDensity

namespace RWZ.LowFrequencyBranchFirst.ZeroTail
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- The actual zero-frequency tail after subtracting its double-pole
model is inverse-cube bounded. This consumes the SAME E0 tail gain;
it is not a formal free-tail assignment. -/
theorem actual_zero_remainder_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    ∃ U C : ℝ, 0 ≤ U ∧ t ≤ U ∧ 0 < C ∧ ∀ u : ℝ, U ≤ u →
      ‖remainder ell A σ t u‖ ≤ C/(1+u)^3 := by
  obtain ⟨U,CR,hU,htU,hCR,hR⟩ := actual_remainder_tail_bound ell hell hA hσ t
  obtain ⟨CE,hCE,hE⟩ := Frequency.actual_zero_ratio_uniform_bound ell hell hA hσ
  obtain ⟨CG,hCG,hG⟩ := actual_zero_ratio_tail_gain ell hell hA hσ
  obtain ⟨CL,hCL,hL⟩ := actual_log_density_bound hA hσ
  obtain ⟨c,C0,hc,_hC0,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  let D := (CR*CE+CL*CG)/c
  have hD : 0 < D := by dsimp [D];positivity
  refine ⟨U,(‖poleCoefficient ell‖+1)*D,hU,htU,by positivity,?_⟩
  intro u hu
  have hu0 : 0 ≤ u := hU.trans hu
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have him : |(exteriorRayPoint A 0 σ u).im|=u := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu0]
  have hl : c*(1+u) ≤ ‖r‖ := by
    simpa only [him] using (hgeom (exteriorRayPoint A 0 σ u) (by simp [exterior_ray_re])).1
  have hr : 0 < ‖r‖ := (by positivity : 0 < c*(1+u)).trans_le hl
  have hfirst : ‖(actualRemainderDensity ell A σ t u/r)*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u‖ ≤
      (CR*CE/c)/(1+u)^3 := by
    rw [norm_mul,norm_div]
    calc
      _ ≤ ((CR/(1+u)^2)/(c*(1+u)))*CE := mul_le_mul
        (div_le_div₀ (by positivity) (hR u hu) (by positivity) hl) (hE u hu0) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hc.ne',show 1+u ≠ 0 by linarith];ring
  have hsecond : ‖(speed σ*lowFrequencyAmplitudeF r/r^2)*(lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1)‖ ≤
      (CL*CG/c)/(1+u)^3 := by
    have heq : speed σ*lowFrequencyAmplitudeF r/r^2=(speed σ*lowFrequencyAmplitudeF r/r)/r := by
      simp only [pow_two,div_div]
    rw [heq,norm_mul,norm_div]
    calc
      _ ≤ ((CL/(1+u))/(c*(1+u)))*(CG/(1+u)) := mul_le_mul
        (div_le_div₀ (by positivity) (hL u hu0) (by positivity) hl) (hG u hu0) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hc.ne',show 1+u ≠ 0 by linarith];ring
  rw [actual_zero_density_decomposition ell hA hσ t u (htU.trans hu),norm_mul]
  change ‖poleCoefficient ell‖*‖(actualRemainderDensity ell A σ t u/r)*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u+
    (speed σ*lowFrequencyAmplitudeF r/r^2)*(lowFrequencyAmplitudeVerticalZeroRatio ell A σ u-1)‖ ≤ _
  calc
    _ ≤ (‖poleCoefficient ell‖+1)*((CR*CE/c)/(1+u)^3+(CL*CG/c)/(1+u)^3) := mul_le_mul
      (by linarith) ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [D];ring

end RWZ.LowFrequencyBranchFirst.ZeroTail
