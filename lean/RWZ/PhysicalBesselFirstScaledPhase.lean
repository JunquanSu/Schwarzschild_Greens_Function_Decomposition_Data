import RWZ.PhysicalBesselFirstScaled

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_sqrt_positive_scale (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : s ≠ 0) :
    besselSecondSqrt ((r:ℂ)*s) = (sqrt r:ℂ)*besselSecondSqrt s := by
  have he := bessel_second_sqrt_ofReal hr
  unfold besselSecondSqrt at he ⊢
  rw [←Complex.ofReal_log hr.le] at he
  rw [Complex.log_ofReal_mul hr hs,add_div,Complex.exp_add,he]

theorem physical_bessel_first_scale_denominator (ν : ℝ) (hν : 0 < ν) :
    ν^2*(sqrt (2/ν))^3 = 2*sqrt 2*sqrt ν := by
  let r := sqrt (2/ν)
  have hr : r^2 = 2/ν := sq_sqrt (by positivity)
  have hp : sqrt ν*r = sqrt 2 := by
    dsimp [r]
    rw [←sqrt_mul hν.le]
    congr 1
    field_simp
  change ν^2*r^3 = _
  calc
    _ = 2*ν*r := by
      rw [show r^3 = r^2*r by ring,hr]
      field_simp
      ring
    _ = 2*sqrt ν*(sqrt ν*r) := by
      have h := sq_sqrt hν.le
      linear_combination -(2*r)*h
    _ = _ := by rw [hp]; ring

/-- Exact source first-order phase, with all frequency and sqrt factors. -/
theorem physical_bessel_first_term_source_phase (L ν : ℝ) (s : ℂ) (hν : 0 < ν) (hs : s ≠ 0) :
    physicalBesselFirstTerm L ν s =
      Complex.I*((1-(L:ℂ))/(2*(sqrt 2:ℂ)))/(sqrt ν:ℂ)/(besselSecondSqrt s)^3 := by
  have ha : 0 < 2/ν := by positivity
  have hν0 : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hν)
  have hroot : besselSecondSqrt s ≠ 0 := Complex.exp_ne_zero _
  have ha0 : (sqrt (2/ν):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_pos.2 ha))
  have h2 : (sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_pos.2 (by norm_num)))
  have hνr : (sqrt ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_pos.2 hν))
  have harg : 2*s/(ν:ℂ) = ((2/ν:ℝ):ℂ)*s := by push_cast; ring
  have hscale : besselSecondSqrt (2*s/(ν:ℂ)) = (sqrt (2/ν):ℂ)*besselSecondSqrt s := by
    rw [harg]
    exact physical_bessel_sqrt_positive_scale (2/ν) ha s hs
  have hden : (ν:ℂ)^2*(sqrt (2/ν):ℂ)^3 = 2*(sqrt 2:ℂ)*(sqrt ν:ℂ) := by
    exact_mod_cast physical_bessel_first_scale_denominator ν hν
  have hphase : physicalBesselFirstTerm L ν s =
      Complex.I*(1-(L:ℂ))/((ν:ℂ)^2*(sqrt (2/ν):ℂ)^3*(besselSecondSqrt s)^3) := by
    unfold physicalBesselFirstTerm physicalBesselExteriorRoot
    rw [hscale,mul_pow,mul_pow,show Complex.I^3 = -Complex.I by norm_num]
    field_simp [hν0,ha0,hroot,h2,hνr]
    ring_nf
    norm_num
  rw [hphase,hden]
  field_simp [h2,hνr,hroot]

end RWZ
