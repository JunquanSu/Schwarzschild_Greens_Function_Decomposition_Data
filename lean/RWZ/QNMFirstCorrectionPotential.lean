import RWZ.PhysicalBesselFirstScaledSource
import RWZ.CriticalCollarPotential

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def rightPoint (t : ℝ) : ℂ := 1-I*(t:ℂ)

noncomputable def firstPotential (ell : ℕ) (R t : ℝ) : ℂ :=
  I*((1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ)))/(sqrt R:ℂ)/(besselSecondSqrt (rightPoint t))^3

/-- Frequency variation is exact; it is not discarded in the actual error. -/
noncomputable def firstProfile (ell : ℕ) (s : ℂ) (R t : ℝ) : ℂ :=
  ((R:ℂ)^2/s^2)*firstPotential ell R t

theorem right_point_re (t : ℝ) : (rightPoint t).re=1 := by simp [rightPoint]

theorem right_point_nonzero (t : ℝ) : rightPoint t≠0 := by
  intro he
  have hr := congrArg Complex.re he
  rw [right_point_re] at hr
  norm_num at hr

theorem right_point_norm_lower (t : ℝ) : 1≤‖rightPoint t‖ := by
  simpa only [right_point_re,abs_one] using Complex.abs_re_le_norm (rightPoint t)

theorem physical_point_dictionary (R t : ℝ) :
    (π:ℂ)*I+rightPoint t/(R:ℂ)=criticalCollarPoint R t := by
  simp [criticalCollarPoint,criticalExteriorDomainPoint,rightPoint]

theorem scaled_point_dictionary (s : ℂ) (R t : ℝ) :
    s/(R:ℂ)*rightPoint t=criticalCollarScaled s R t := by
  unfold rightPoint criticalCollarScaled
  ring

/-- Actual physical coefficient after extracting its actual first profile.
All constants are supplied by the actual Laurent/inverse proof. -/
theorem actual_profile_remainder (ell : ℕ) :
    ∃B ξ : ℝ,0<B ∧ 0<ξ ∧ ∀(R a t : ℝ) (s : ℂ),
      0<R → 2*a≤R → ‖s+(R:ℂ)‖≤a → ‖rightPoint t‖<ξ^2*R/2 →
      (R*sqrt R*sqrt ‖rightPoint t‖)*
        ‖criticalCollarCoefficient ell s R t-firstProfile ell s R t‖≤4*B := by
  obtain ⟨B,ξ,hB,hξ,h⟩ := physical_bessel_first_scaled_source ell
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro R a t s hR ha hs hcut
  have hn := critical_collar_frequency_lower ha hs
  have hsp : 0<‖s‖ := (show 0<R/2 by linarith).trans_le hn
  have hs0 : s≠0 := norm_pos_iff.mp hsp
  have hR0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hd0 := right_point_nonzero t
  have hbase := h R hR (rightPoint t) (by rw [right_point_re];norm_num) hcut
  change (R*sqrt R*sqrt ‖rightPoint t‖)*
    ‖exteriorPotential .axial ell ((π:ℂ)*I+rightPoint t/(R:ℂ))/(R:ℂ)^2-
      3/(4*(rightPoint t)^2)-firstPotential ell R t‖≤B at hbase
  rw [physical_point_dictionary] at hbase
  have heq : criticalCollarCoefficient ell s R t-firstProfile ell s R t=
      ((R:ℂ)^2/s^2)*(exteriorPotential .axial ell (criticalCollarPoint R t)/(R:ℂ)^2-
        3/(4*(rightPoint t)^2)-firstPotential ell R t) := by
    unfold criticalCollarCoefficient firstProfile
    rw [←scaled_point_dictionary]
    simp only [div_pow,mul_pow]
    field_simp [hs0,hR0,hd0]
    ring_nf
    field_simp [hs0,hR0,hd0]
    ring
  have hratio : ‖(R:ℂ)^2/s^2‖≤4 := by
    rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ (sq_pos_of_pos hsp)).mpr
    nlinarith only [hn,sq_nonneg (‖s‖-R/2),hR]
  rw [heq,norm_mul]
  calc
    _≤4*((R*sqrt R*sqrt ‖rightPoint t‖)*
      ‖exteriorPotential .axial ell (criticalCollarPoint R t)/(R:ℂ)^2-
        3/(4*(rightPoint t)^2)-firstPotential ell R t‖) := by
      have hm := mul_le_mul_of_nonneg_right hratio
        (norm_nonneg (exteriorPotential .axial ell (criticalCollarPoint R t)/(R:ℂ)^2-
          3/(4*(rightPoint t)^2)-firstPotential ell R t))
      nlinarith only [mul_le_mul_of_nonneg_left hm
        (show 0≤R*sqrt R*sqrt ‖rightPoint t‖ by positivity)]
    _≤4*B := mul_le_mul_of_nonneg_left hbase (by norm_num)

end RWZ.QNMFirstCorrection
