import RWZ.ExteriorMatchingEndpoint

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def fixedCollarPoint (R t : ℝ) : ℂ :=
  Complex.I*(Real.pi:ℂ)+(1-Complex.I*(t:ℂ))/(R:ℂ)
noncomputable def affineBesselPoint (s : ℂ) (R t : ℝ) : ℂ :=
  (s/(R:ℂ))*(1-Complex.I*(t:ℂ))
noncomputable def affineBesselSpeed (s : ℂ) (R : ℝ) : ℂ := -Complex.I*s/(R:ℂ)
noncomputable def transferTime (R B t : ℝ) : ℝ := B-Real.pi+t/R
noncomputable def transferState (ell : ℕ) (a R B : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  (Complex.exp (s*(Complex.I*(Real.pi:ℂ)))*(actualState ell a R B s (transferTime R B t)).1,
   -Complex.exp (s*(Complex.I*(Real.pi:ℂ)))*(actualState ell a R B s (transferTime R B t)).2)
noncomputable def affineActualPerturbation (ell : ℕ) (s : ℂ) (R t : ℝ) : ℂ :=
  exteriorPotential .axial ell (fixedCollarPoint R t)/s^2-3/(4*(affineBesselPoint s R t)^2)

theorem fixed_collar_descent_point {R : ℝ} (hR : R ≠ 0) (B t : ℝ) :
    ExteriorCollar.descentPoint (1/R) B 1 (transferTime R B t) = fixedCollarPoint R t := by
  unfold ExteriorCollar.descentPoint ExteriorCollar.base ExteriorJost.speed transferTime fixedCollarPoint
  push_cast
  field_simp
  ring

theorem fixed_collar_point_re (R t : ℝ) : (fixedCollarPoint R t).re = 1/R := by
  unfold fixedCollarPoint
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

theorem fixed_collar_physical (R t : ℝ) (hR : 0 < R) :
    fixedCollarPoint R t ∈ exteriorAnalyticDomain := by
  left
  change 0 < (fixedCollarPoint R t).re
  rw [fixed_collar_point_re]
  positivity

theorem affine_bessel_coordinate {R : ℝ} (hR : R ≠ 0) (s : ℂ) (t : ℝ) :
    s*(fixedCollarPoint R t-Complex.I*(Real.pi:ℂ)) = affineBesselPoint s R t := by
  unfold fixedCollarPoint affineBesselPoint
  field_simp

theorem affine_bessel_point_derivative (s : ℂ) (R t : ℝ) :
    HasDerivAt (affineBesselPoint s R) (affineBesselSpeed s R) t := by
  have he := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_sub 1
  convert he.const_mul (s/(R:ℂ)) using 1
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,affineBesselSpeed]
  ring

theorem transfer_time_derivative (R B t : ℝ) :
    HasDerivAt (transferTime R B) (1/R) t := by
  simpa only [transferTime,one_div,one_mul] using ((hasDerivAt_id t).div_const R).const_add (B-Real.pi)

/-- SAME actual physical state, now in the affine Bessel coordinate.
No generic matching solution or desired perturbation bound is assumed. -/
theorem transfer_state_rows (ell : ℕ) (hell : 2 ≤ ell) (a B : ℝ)
    {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => (transferState ell a R B s u).1)
      (affineBesselSpeed s R*(transferState ell a R B s t).2) t ∧
    HasDerivAt (fun u => (transferState ell a R B s u).2)
      (affineBesselSpeed s R*(1+3/(4*(affineBesselPoint s R t)^2)+affineActualPerturbation ell s R t)*
        (transferState ell a R B s t).1) t := by
  have hr := actual_state_rows ell hell a B hR s (transferTime R B t)
  have hq := ((hr.1.scomp t (transfer_time_derivative R B t)).const_mul (Complex.exp (s*(Complex.I*(Real.pi:ℂ)))))
  have hp := ((hr.2.scomp t (transfer_time_derivative R B t)).const_mul (-Complex.exp (s*(Complex.I*(Real.pi:ℂ)))))
  constructor
  · convert hq using 1
    simp only [transferState,affineBesselSpeed,ExteriorCollar.descentK,ExteriorJost.speed,
      Complex.ofReal_one,one_mul,Complex.real_smul,Complex.ofReal_div]
    field_simp
    ring
  · convert hp using 1
    simp only [transferState,affineBesselSpeed,ExteriorCollar.descentK,ExteriorJost.speed,
      ExteriorCollar.descentWeight,ExteriorCollar.descentPotential,Complex.ofReal_one,one_mul,
      Complex.real_smul,Complex.ofReal_div,affineActualPerturbation]
    rw [fixed_collar_descent_point (ne_of_gt hR)]
    ring_nf
    field_simp [hs,Complex.ofReal_ne_zero.mpr (ne_of_gt hR)]
    ring

theorem transfer_start_time {R : ℝ} (hR : 0 < R) (B : ℝ) :
    transferTime R B (-Real.sqrt R) = matchingTime R B := by
  have he := radius_gap_identity hR
  unfold transferTime matchingTime
  field_simp
  nlinarith

end RWZ.ExteriorMatchingEndpoint
