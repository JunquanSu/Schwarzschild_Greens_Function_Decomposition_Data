import RWZ.CriticalBesselRay

/-! A fixed physical spatial path for all frequencies in one disk.
No physical solution or connection error is a premise in this file. -/
namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def criticalCollarPoint (R t : ℝ) : ℂ :=
  criticalExteriorDomainPoint + (1-Complex.I*(t:ℂ))/(R:ℂ)

noncomputable def criticalCollarScaled (s : ℂ) (R t : ℝ) : ℂ :=
  s*((1-Complex.I*(t:ℂ))/(R:ℂ))

noncomputable def criticalCollarCoefficient (ell : ℕ) (s : ℂ) (R t : ℝ) : ℂ :=
  exteriorPotential .axial ell (criticalCollarPoint R t)/s^2 -
    3/(4*(criticalCollarScaled s R t)^2)

theorem critical_collar_point_re (R t : ℝ) :
    (criticalCollarPoint R t).re = 1/R := by
  simp [criticalCollarPoint,criticalExteriorDomainPoint,Complex.div_re,
    Complex.normSq_ofReal]

theorem critical_collar_point_right {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 < (criticalCollarPoint R t).re := by
  rw [critical_collar_point_re]
  positivity

theorem critical_collar_offset (s : ℂ) (R t : ℝ) :
    s*criticalExteriorDomainOffset (criticalCollarPoint R t) =
      criticalCollarScaled s R t := by
  simp [criticalExteriorDomainOffset,criticalCollarPoint,criticalCollarScaled]

theorem critical_collar_point_radius {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ‖criticalCollarPoint R t-criticalExteriorDomainPoint‖ ≤ (1+|t|)/R := by
  have hb := norm_sub_le (1:ℂ) (Complex.I*(t:ℂ))
  simp only [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at hb
  simp only [criticalCollarPoint,add_sub_cancel_left,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR]
  exact div_le_div_of_nonneg_right hb hR.le

theorem critical_collar_frequency_norm {s : ℂ} {a R : ℝ}
    (hDisk : ‖s+(R:ℂ)‖ ≤ a) : R-a ≤ ‖s‖ := by
  have hb : ‖(R:ℂ)‖ ≤ ‖s+(R:ℂ)‖+‖s‖ := by
    calc
      ‖(R:ℂ)‖ = ‖(s+(R:ℂ))-s‖ := by congr 1; ring
      _ ≤ ‖s+(R:ℂ)‖+‖s‖ := norm_sub_le _ _
  have hR : R ≤ ‖(R:ℂ)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using le_abs_self R
  linarith only [hb,hR,hDisk]

theorem critical_collar_frequency_lower {s : ℂ} {a R : ℝ}
    (haR : 2*a ≤ R) (hDisk : ‖s+(R:ℂ)‖ ≤ a) : R/2 ≤ ‖s‖ := by
  have hb := critical_collar_frequency_norm hDisk
  linarith

theorem critical_collar_scaled_ne_zero {s : ℂ} {R : ℝ} (hs : s ≠ 0)
    (hR : R ≠ 0) (t : ℝ) : criticalCollarScaled s R t ≠ 0 := by
  apply mul_ne_zero hs
  apply div_ne_zero
  · intro hz
    have hr := congrArg Complex.re hz
    norm_num [Complex.mul_re] at hr
  · exact_mod_cast hR

/-- Actual physical RW coefficient, uniform over the frequency disk and the
whole fixed spatial window. The geometric smallness condition is made
automatic by a radius threshold in the subsequent consumer. -/
theorem critical_collar_actual_weighted_coefficient :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ell : ℕ) (s : ℂ) (a R t : ℝ),
      0 < R → 2*a ≤ R → ‖s+(R:ℂ)‖ ≤ a → |t| ≤ sqrt R →
      (1+sqrt R)/R < ε →
      sqrt R * ‖criticalCollarScaled s R t‖ * sqrt ‖criticalCollarScaled s R t‖ *
        ‖criticalCollarCoefficient ell s R t‖ ≤ sqrt 2 * criticalBesselConstant ell := by
  obtain ⟨ε,hε,hactual⟩ := critical_exterior_domain_rw_uniform
  refine ⟨ε,hε,?_⟩
  intro ell s a R t hR haR hDisk ht hsmall
  have hsLower := critical_collar_frequency_lower haR hDisk
  have hsPos : 0 < ‖s‖ := lt_of_lt_of_le (by linarith : (0:ℝ) < R/2) hsLower
  have hs : s ≠ 0 := norm_pos_iff.mp hsPos
  have hloc : ‖criticalCollarPoint R t-criticalExteriorDomainPoint‖ < ε := by
    calc
      _ ≤ (1+|t|)/R := critical_collar_point_radius hR t
      _ ≤ (1+sqrt R)/R := div_le_div_of_nonneg_right (by linarith) hR.le
      _ < ε := hsmall
  have hb := hactual (criticalCollarPoint R t)
    (critical_collar_point_right hR t) hloc ell s hs
  rw [critical_collar_offset] at hb
  change sqrt ‖s‖ * ‖criticalCollarScaled s R t‖ * sqrt ‖criticalCollarScaled s R t‖ *
    ‖criticalCollarCoefficient ell s R t‖ ≤ criticalBesselConstant ell at hb
  have hr : sqrt R ≤ sqrt 2 * sqrt ‖s‖ := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact sqrt_le_sqrt (by linarith)
  have hnon : 0 ≤ ‖criticalCollarScaled s R t‖ * sqrt ‖criticalCollarScaled s R t‖ *
      ‖criticalCollarCoefficient ell s R t‖ := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr hnon
  have h2 := mul_le_mul_of_nonneg_left hb (sqrt_nonneg 2)
  nlinarith only [h1,h2]

theorem critical_collar_actual_coefficient :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ell : ℕ) (s : ℂ) (a R t : ℝ),
      0 < R → 2*a ≤ R → ‖s+(R:ℂ)‖ ≤ a → |t| ≤ sqrt R →
      (1+sqrt R)/R < ε →
      ‖criticalCollarCoefficient ell s R t‖ ≤
        (sqrt 2 * criticalBesselConstant ell / sqrt R) /
          (‖criticalCollarScaled s R t‖ * sqrt ‖criticalCollarScaled s R t‖) := by
  obtain ⟨ε,hε,hactual⟩ := critical_collar_actual_weighted_coefficient
  refine ⟨ε,hε,?_⟩
  intro ell s a R t hR haR hDisk ht hsmall
  have hsPos : 0 < ‖s‖ := lt_of_lt_of_le (by linarith : (0:ℝ) < R/2)
    (critical_collar_frequency_lower haR hDisk)
  have hz : 0 < ‖criticalCollarScaled s R t‖ := norm_pos_iff.mpr
    (critical_collar_scaled_ne_zero (norm_pos_iff.mp hsPos) hR.ne' t)
  apply (le_div_iff₀ (mul_pos hz (sqrt_pos.mpr hz))).mpr
  apply (le_div_iff₀ (sqrt_pos.mpr hR)).mpr
  have hb := hactual ell s a R t hR haR hDisk ht hsmall
  nlinarith only [hb]

end RWZ
