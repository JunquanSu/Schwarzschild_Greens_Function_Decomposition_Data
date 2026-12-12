import RWZ.QNMFirstCorrectionPotential
import RWZ.QNMFirstCorrectionGeometry

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def firstAmplitude (ell : ℕ) : ℝ :=
  ‖I*((1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ)))‖

theorem first_amplitude_nonneg (ell : ℕ) : 0≤firstAmplitude ell := norm_nonneg _

theorem right_point_sqrt_cube (t : ℝ) :
    ‖besselSecondSqrt (rightPoint t)‖^3=‖rightPoint t‖*sqrt ‖rightPoint t‖ := by
  have hs : rightPoint t∈Complex.slitPlane := Or.inl (by rw [right_point_re];norm_num)
  have hsq := congrArg norm (bessel_second_sqrt_sq hs)
  simp only [norm_pow] at hsq
  have hroot : sqrt ‖rightPoint t‖=‖besselSecondSqrt (rightPoint t)‖ := by
    rw [←hsq,Real.sqrt_sq (norm_nonneg _)]
  rw [hroot,pow_succ,hsq]

theorem first_potential_weighted (ell : ℕ) {R : ℝ} (hR : 0<R) (t : ℝ) :
    (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖firstPotential ell R t‖=firstAmplitude ell := by
  have hdn : 0<‖rightPoint t‖ := zero_lt_one.trans_le (right_point_norm_lower t)
  have hsR : sqrt R≠0 := (sqrt_pos.mpr hR).ne'
  have hsD : sqrt ‖rightPoint t‖≠0 := (sqrt_pos.mpr hdn).ne'
  unfold firstPotential firstAmplitude
  rw [norm_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),right_point_sqrt_cube]
  field_simp [hsR,hdn.ne',hsD]
  ring

theorem frequency_ratio_bound {R a : ℝ} {s : ℂ} (hR : 0<R)
    (ha : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) : ‖(R:ℂ)^2/s^2‖≤4 := by
  have hn := critical_collar_frequency_lower ha hs
  have hsp : 0<‖s‖ := (show 0<R/2 by linarith).trans_le hn
  rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  apply (div_le_iff₀ (sq_pos_of_pos hsp)).mpr
  nlinarith only [hn,sq_nonneg (‖s‖-R/2),hR]

theorem first_profile_weighted (ell : ℕ) {R a : ℝ} {s : ℂ}
    (hR : 0<R) (ha : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) (t : ℝ) :
    (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖firstProfile ell s R t‖≤4*firstAmplitude ell := by
  unfold firstProfile
  rw [norm_mul]
  calc
    _=‖(R:ℂ)^2/s^2‖*((sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖firstPotential ell R t‖) := by ring
    _=‖(R:ℂ)^2/s^2‖*firstAmplitude ell := by rw [first_potential_weighted ell hR]
    _≤4*firstAmplitude ell := mul_le_mul_of_nonneg_right (frequency_ratio_bound hR ha hs) (first_amplitude_nonneg ell)

/-- Actual local L1 profile, extended to the longer first-correction scale. -/
theorem actual_weighted_profile (ell : ℕ) :
    ∃ξ C : ℝ,0<ξ ∧ 0<C ∧ ∀(R a t : ℝ) (s : ℂ),
      0<R → 2*a≤R → ‖s+(R:ℂ)‖≤a → ‖rightPoint t‖<ξ^2*R/2 →
      (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖criticalCollarCoefficient ell s R t‖≤C := by
  obtain ⟨B,ξ,hB,hξ,hb⟩ := actual_profile_remainder ell
  refine ⟨ξ,4*firstAmplitude ell+2*B*ξ^2+1,hξ,by have hAmp:=first_amplitude_nonneg ell;positivity,?_⟩
  intro R a t s hR ha hs hcut
  have hbase := hb R a t s hR ha hs hcut
  have hfirst := first_profile_weighted ell hR ha hs t
  have hratio : ‖rightPoint t‖/R≤ξ^2/2 := (div_le_iff₀ hR).mpr (by linarith only [hcut])
  have he : (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*
      ‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖≤2*B*ξ^2 := by
    calc
      _=(‖rightPoint t‖/R)*((R*sqrt R*sqrt ‖rightPoint t‖)*
        ‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖) := by field_simp;ring
      _≤(ξ^2/2)*(4*B) := mul_le_mul hratio hbase (by positivity) (by positivity)
      _=2*B*ξ^2 := by ring
  have htriangle : ‖criticalCollarCoefficient ell s R t‖≤
      ‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖+‖firstProfile ell s R t‖ := by
    calc
      _=‖(criticalCollarCoefficient ell s R t-firstProfile ell s R t)+firstProfile ell s R t‖ := by rw [sub_add_cancel]
      _≤_ := norm_add_le _ _
  have hm := mul_le_mul_of_nonneg_left htriangle
    (show 0≤sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖ by positivity)
  nlinarith only [hm,he,hfirst]

end RWZ.QNMFirstCorrection
