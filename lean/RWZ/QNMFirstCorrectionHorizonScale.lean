import RWZ.QNMFirstCorrectionHorizonRoot
import RWZ.PhysicalBesselFirstScaledPhase

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonRoot (ν : ℝ) (d : ℂ) : ℂ := besselSecondSqrt (2*d/(ν:ℂ))
noncomputable def horizonFirstTerm (L ν : ℝ) (d : ℂ) : ℂ :=
  (1-(L:ℂ))/(ν:ℂ)^2/(horizonRoot ν d)^3

theorem horizon_root_square {ν : ℝ} {d : ℂ} (hν : 0<ν) (hd : 0<d.re) :
    (horizonRoot ν d)^2=2*d/(ν:ℂ) :=
  bessel_second_sqrt_sq (Or.inl (physical_bessel_exterior_root_argument ν d hν hd))

theorem horizon_root_norm {ν : ℝ} {d : ℂ} (hν : 0<ν) (hd : 0<d.re) :
    ‖horizonRoot ν d‖^2=2*‖d‖/ν := by
  rw [←norm_pow,horizon_root_square hν hd,norm_div,norm_mul]
  norm_num only [Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]

/-- The actual LEFT branch has no extra i in its first source coefficient.
This contrasts with the separately fixed principal RIGHT exterior chart. -/
theorem horizon_first_term_source_phase (L ν : ℝ) (d : ℂ) (hν : 0<ν) (hd : d≠0) :
    horizonFirstTerm L ν d=
      ((1-(L:ℂ))/(2*(sqrt 2:ℂ)))/(sqrt ν:ℂ)/(besselSecondSqrt d)^3 := by
  have ha : 0<2/ν := by positivity
  have hν0 : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hr : besselSecondSqrt d≠0 := Complex.exp_ne_zero _
  have ha0 : (sqrt (2/ν):ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr ha).ne'
  have h2 : (sqrt 2:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hνr : (sqrt ν:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr hν).ne'
  have harg : 2*d/(ν:ℂ)=((2/ν:ℝ):ℂ)*d := by push_cast;ring
  have hs : horizonRoot ν d=(sqrt (2/ν):ℂ)*besselSecondSqrt d := by
    unfold horizonRoot
    rw [harg]
    exact physical_bessel_sqrt_positive_scale (2/ν) ha d hd
  have hden : (ν:ℂ)^2*(sqrt (2/ν):ℂ)^3=2*(sqrt 2:ℂ)*(sqrt ν:ℂ) := by
    exact_mod_cast physical_bessel_first_scale_denominator ν hν
  unfold horizonFirstTerm
  rw [hs,mul_pow]
  have hid : (1-(L:ℂ))/(ν:ℂ)^2/((sqrt (2/ν):ℂ)^3*(besselSecondSqrt d)^3)=
      (1-(L:ℂ))/((ν:ℂ)^2*(sqrt (2/ν):ℂ)^3)/(besselSecondSqrt d)^3 := by ring
  rw [hid,hden]
  field_simp [h2,hνr,hr]

end RWZ.QNMFirstCorrection
